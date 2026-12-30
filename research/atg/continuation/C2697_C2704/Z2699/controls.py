"""Actual historical EF checker: arbitrary logarithmic proof-reply view via inert arena padding."""
from pathlib import Path
import itertools,sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF

def parse_arena(proof):
    D=EF.N.Decode(proof)
    nodes=[]
    for _ in range(D.nat()):
        op=D.nat()
        nodes.append((op,)+tuple(D.nat() for _ in range(EF.arity[op])))
    return nodes,proof[D.i:]

def pack_arena(nodes,suffix):
    return bytes(EF.N.encnat(len(nodes))+[b for node in nodes for x in node for b in EF.N.encnat(x)])+suffix

def decoration(proof,bits):
    nodes,suffix=parse_arena(proof)
    assert pack_arena(nodes,suffix)==proof
    used={n[1] for n in nodes if n[0]==2}
    pairs=[]
    for k in range(1,len(nodes)+len(bits)+1):
        if 2*k not in used and 2*k+1 not in used:
            pairs.append(k)
    assert len(pairs)>=len(bits)
    extra=[(2,2*k+bit) for k,bit in zip(pairs,bits)]
    return pack_arena(nodes+extra,suffix)

def view(q,n):
    if n==0:return ()
    ns,_=parse_arena(q)
    assert all(u[0]==2 for u in ns[-n:])
    return tuple(u[1]%2 for u in ns[-n:])

P=R/'C2545_C2552/R2545'
raw=(P/'small.raw.bits').read_bytes(); proof=(P/'small.ef.bits').read_bytes()
assert EF.check_ef(raw,proof)
checks=0; max_over=0
for h in range(1,8):
    for bits in itertools.product((0,1),repeat=h):
        q=decoration(proof,bits)
        old,tail=parse_arena(proof); new,tail2=parse_arena(q)
        assert old==new[:len(old)] and tail==tail2
        assert len(q)>len(proof) and EF.check_ef(raw,q) and view(q,h)==bits
        assert not EF.check_ef(raw,q[:-1])
        # Actual bit physical cap is enforced separately: use exact lengths.
        assert len(proof)<len(q)
        max_over=max(max_over,len(q)-len(proof));checks+=1
        # Materialize representative actual Lean cross-print files.
        if h==7 and all(bits):
            out=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp/z2699')
            out.mkdir(parents=True,exist_ok=True)
            (out/'proof.bits').write_bytes(q)
            (out/'raw.bits').write_bytes(raw)
            (out/'truncated.bits').write_bytes(q[:-1])
print('accepted decorated actual EF words',checks,'truncation rejects',checks,
      'max extra physical bits',max_over,'old length',len(proof),'raw length',len(raw))
