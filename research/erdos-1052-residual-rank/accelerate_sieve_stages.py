"""Resume the seventh stage with a checked equality bridge and prepare later stages."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

from segment_sieve_lookup import segmented, write_changed

PROJECT = Path(__file__).resolve().parent
STAGE = 'SieveStage29'
FAST = STAGE + 'Segmented'


def file_hash(path):
    return sha256(path.read_bytes()).hexdigest()


def link_source(target, source):
    if target.is_symlink() and target.resolve() == source.resolve():
        return
    if target.exists() or target.is_symlink():
        raise ValueError(f'unexpected existing path {target}')
    target.symlink_to(source.resolve())


def earlier_proofs(old, out, names, prerequisite):
    # The earlier runner hashed all baseline sources and the prior stage object.
    original = sha256(prerequisite.read_bytes())
    for name in names:
        original.update((old/(name+'.lean')).read_bytes())
    digest = original.hexdigest()
    manifest_path = out/'imported-proofs.json'
    if manifest_path.exists():
        previous = json.loads(manifest_path.read_text())
        count = len(previous['objects'])
    else:
        count = 0
        for name in names[:-1]:
            if not (old/(name+'.verified')).is_file():
                break
            count += 1
    if count < 1 or count >= len(names):
        raise ValueError('the baseline data module must already be verified')
    objects = {}
    for name in names[:count]:
        marker = old/(name+'.verified')
        binary = old/(name+'.olean')
        if marker.read_text().strip() != digest or binary.stat().st_size == 0:
            raise ValueError(f'baseline check mismatch for {name}')
        objects[name] = file_hash(binary)
        link_source(out/binary.name,binary)
    manifest = {'baseline_digest':digest,'prerequisite':file_hash(prerequisite),'objects':objects}
    if manifest_path.exists() and previous != manifest:
        raise ValueError('verified prefix changed since the accelerated build started')
    write_changed(manifest_path, json.dumps(manifest, indent=2)+'\n')
    return count,manifest_path


def fast_part(source):
    body = source.replace(f'import {STAGE}Data',f'import {FAST}Bridge')
    body = body.replace(f'Erdos1052.{STAGE}',f'Erdos1052.{FAST}')
    matches = re.findall(r'^theorem (b(\d+)_(\d+)) : Block atIndex',body,re.M)
    if len(matches) != 1:
        raise ValueError('expected one exported interval theorem')
    name,start,size = matches[0]
    return body + f'''
namespace Erdos1052.{STAGE}
open SieveFiniteBlocks

theorem {name} : Block atIndex {start} {size} := by
  rw [← Erdos1052.{FAST}.lookup_agrees]
  exact Erdos1052.{FAST}.{name}

#print axioms {name}
end Erdos1052.{STAGE}
'''


def stage_seven(run):
    old = PROJECT/'recursive-stage-seven'
    out = PROJECT/'recursive-stage-seven-segmented'
    out.mkdir(exist_ok=True)
    names = (old/'modules.txt').read_text().splitlines()
    if names[0] != STAGE+'Data' or names[-1] != STAGE:
        raise ValueError('unexpected baseline stage manifest')
    count,prerequisite = earlier_proofs(old,out,names,PROJECT/'SieveStage23.olean')
    source = (old/(STAGE+'Data.lean')).read_text()
    packed = segmented(source).replace(f'Erdos1052.{STAGE}',f'Erdos1052.{FAST}')
    write_changed(out/(FAST+'Data.lean'),packed)
    write_changed(out/(FAST+'Bridge.lean'),f'''import {STAGE}Data
import {FAST}Data

namespace Erdos1052.{FAST}
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem lookup_agrees : atIndex = Erdos1052.{STAGE}.atIndex := by rfl

#print axioms lookup_agrees
end Erdos1052.{FAST}
''')
    modules = [FAST+'Data',FAST+'Bridge']
    assembly = (old/(STAGE+'.lean')).read_text()
    for name in names[count:-1]:
        replacement = name.replace(STAGE,FAST,1)
        source = (old/(name+'.lean')).read_text()
        write_changed(out/(replacement+'.lean'), fast_part(source))
        prior = f'import {name}\n'
        if assembly.count(prior) != 1:
            raise ValueError(f'unexpected assembly import for {name}')
        assembly = assembly.replace(prior,f'import {replacement}\n')
        modules.append(replacement)
    modules.append(STAGE)
    write_changed(out/(STAGE+'.lean'),assembly)
    write_changed(out/'modules.txt','\n'.join(modules)+'\n')
    print(f'Reusing {count-1} verified intervals. Building {len(modules)-3} accelerated intervals.',flush=True)
    if run:
        subprocess.run([sys.executable,str(PROJECT/'run-sieve-intervals.py'),str(out),str(prerequisite)],
                       check=True)


def future_stages():
    for ordinal,label in [('eight','SieveStage31'),('nine','SieveStage37')]:
        old = PROJECT/f'recursive-stage-{ordinal}'
        out = PROJECT/f'recursive-stage-{ordinal}-segmented'
        out.mkdir(exist_ok=True)
        names = (old/'modules.txt').read_text().splitlines()
        if names[0] != label+'Data' or names[-1]!=label:
            raise ValueError('unexpected stage manifest')
        source = old/(names[0]+'.lean')
        write_changed(out/source.name,segmented(source.read_text()))
        for name in names[1:]:
            link_source(out/(name+'.lean'),old/(name+'.lean'))
        link_source(out/'modules.txt',old/'modules.txt')


if __name__ == '__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['future','prepare','run'])
    action=parser.parse_args().action
    if action=='future':
        future_stages()
    else:
        stage_seven(action=='run')
