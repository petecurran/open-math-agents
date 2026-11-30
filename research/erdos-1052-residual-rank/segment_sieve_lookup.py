"""Factor identical Lean lookup expressions into smaller definitions."""
from pathlib import Path
import re

DECL = re.compile(r'noncomputable def (\w+Chunk) \(i : ℕ\) : ℕ :=\n  ([^\n]+)')


def split_chunk(match):
    name, tree = match.groups()
    leaves = re.findall(r'(?:then|else) ([0-9]+)', tree)
    if not leaves:
        if tree.isdecimal():
            return match.group()
        raise ValueError(f'unrecognized constant lookup in {name}')
    definitions = []

    def divide(left, size, depth):
        if size == 1:
            return leaves[left], leaves[left]
        half = size // 2
        left_new, left_old = divide(left, half, depth + 1)
        right_new, right_old = divide(left + half, size - half, depth + 1)
        head = f'(if i < {left+half} then '
        original = f'{head}{left_old} else {right_old})'
        packed = f'{head}{left_new} else {right_new})'
        if depth and depth % 4 == 0 and size > 4:
            sub = f'{name}Node{left}_{size}'
            definitions.append(f'noncomputable def {sub} (i : ℕ) : ℕ :=\n  {packed}\n')
            packed = f'{sub} i'
        return packed, original

    packed, original = divide(0, len(leaves), 0)
    if original != tree:
        raise ValueError(f'failed to reconstruct every branch and leaf of {name}')
    return '\n'.join([*definitions, f'noncomputable def {name} (i : ℕ) : ℕ :=\n  {packed}'])


def segmented(source):
    if re.search(r'ChunkNode[0-9]+_[0-9]+', source):
        raise ValueError('already segmented')
    result, count = DECL.subn(split_chunk, source)
    if not count or result == source:
        raise ValueError('no balanced lookup tree was segmented')
    return result


def write_changed(file, data):
    if not file.exists() or file.read_text() != data:
        temp = file.with_suffix(file.suffix + '.tmp')
        temp.write_text(data)
        temp.replace(file)
