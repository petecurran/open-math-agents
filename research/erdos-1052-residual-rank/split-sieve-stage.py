"""Split one generated Lean certificate at existing interval proof boundaries."""
from pathlib import Path
from argparse import ArgumentParser
import re

def proof_data(text):
    # Large lookup tables are reduced in the Lean kernel. Generating native
    # code for their nested conditionals can exceed the compiler heartbeat cap.
    text = text.replace('namespace Erdos1052.', 'set_option maxHeartbeats 0\n\nnamespace Erdos1052.', 1)
    return re.sub(r'^(def|instance) ', r'noncomputable \1 ', text, flags=re.M)

def split_stage(source, out, chunk_size):
    source = Path(source)
    stage = source.stem
    data = source.read_text()
    start = data.index('set_option maxRecDepth 16000')
    finish = data.index('private theorem checked')
    options, proofs = data[start:finish].split('private theorem',1)
    proofs = re.findall(r'private theorem b(\d+)_(\d+) : (.*?)(?=private theorem|\Z)',
                        'private theorem'+proofs,re.S)
    nodes = {(int(a),int(n)): body.rstrip() for a,n,body in proofs}
    length = max(n for _,n in nodes)
    assert len(nodes)==len(proofs) and (0,length) in nodes
    out=Path(out); out.mkdir(parents=True,exist_ok=True)
    end = f'end Erdos1052.{stage}\n'
    prelude = f'namespace Erdos1052.{stage}\nopen SievePackedTable SieveTraceGraph SieveForcedWalk SieveFiniteBlocks\n'
    (out / (stage+'Data.lean')).write_text(proof_data(data[:start].replace('private ', '')) + end)
    def emit(items,public=None):
        return ''.join(('' if pair==public else 'private ') + f'theorem b{pair[0]}_{pair[1]} : '+
                       nodes[pair].replace('unfold Block; decide', 'unfold Block; decide +kernel')+'\n' for pair in items)
    final=[]
    shards=[]
    def partition(a,n):
        if n<=chunk_size:
            root=(a,n)
            def descendants(left, size):
                half = size//2
                if (left,half) in nodes and (left+half,size-half) in nodes:
                    yield from descendants(left,half)
                    yield from descendants(left+half,size-half)
                yield left,size
            members = list(descendants(a,n))
            assert members[-1]==root
            name = f'{stage}Part{len(shards):03}'
            (out/(name+'.lean')).write_text(f'import {stage}Data\n\n'+prelude+options+emit(members,root)+end)
            shards.append(name)
        else:
            k=n//2
            partition(a,k); partition(a+k,n-k)
            final.append((a,n))
    partition(0,length)
    last = ''.join('import '+name+'\n' for name in shards)+'\n'+prelude+options+emit(final)+data[finish:]
    (out/(stage+'.lean')).write_text(last)
    (out/'modules.txt').write_text('\n'.join([stage+'Data']+shards+[stage])+'\n')
    print(stage, length, len(shards), 'checkpointed proof intervals')

if __name__=='__main__':
    arg=ArgumentParser(description=__doc__)
    arg.add_argument('source'); arg.add_argument('out'); arg.add_argument('width',type=int)
    a=arg.parse_args();split_stage(a.source,a.out,a.width)
