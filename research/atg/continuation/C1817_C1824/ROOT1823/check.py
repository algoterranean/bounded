"""Actual raw-key persistent nonce fixture plus exact finite tree counts."""
from pathlib import Path
import importlib.util,sys,random,itertools
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
p=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',p)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1823)
sk=Ed25519PrivateKey.from_private_bytes(bytes(range(32)));pk=sk.public_key()
F1=a.encode((((100,1),),((100,0),)))
def message(F,R):return len(F).to_bytes(4,'big')+bytes(F)+R
# literal small contradiction depending on nonce prefix, as in insertion dummy
def F2(R):
    cs=[((0,0),),((0,1),)]
    cs.extend(((i+1,int(bool(R[0]&(1<<i)))),) for i in range(8))
    return a.encode(tuple(cs))
memo={};queries=0
def sign(F,persistent):
    global queries
    if persistent and F in memo:return memo[F]
    R=rng.randbytes(32);s=sk.sign(message(F,R));pk.verify(s,message(F,R))
    if persistent:memo[F]=(R,s)
    queries+=1
    return R,s
fresh={F2(sign(F1,False)[0]) for _ in range(256)}
stable={F2(sign(F1,True)[0]) for _ in range(256)}
assert len(stable)==1 and len(fresh)>100
# profile-tree bound: arbitrary negative bytes can encode next literal key
# but exact token is deterministic per key; positive bytes can vary, only B
# profiles affect coverage labels. Unsafe outputs need not obey profile.
counts=0
for B,r in itertools.product(range(1,6),range(1,6)):
    nodecount=sum((B+2)**i for i in range(r))
    actual={str(path) for i in range(r) for path in itertools.product(range(B+2),repeat=i)}
    assert len(actual)==nodecount
    counts+=len(actual)
# joint erased recovery count with memoized other keys: finite dictionary
# conditioned on every other value, a retained descriptor chooses one output
entropy=0
for L in range(2,8):
    for m in range(1,L):
        N=1<<L;Q=1<<m
        for coefficient in range(5):
            outputs={((coefficient*x)^(x>>1))%N for x in range(Q)}
            assert len(outputs)<=Q
            entropy+=1
print(f'actual signature queries {queries}; fresh root nonce gave {len(fresh)} distinct raw second keys, persistent root nonce gave {len(stable)}')
print(f'{counts} exact abstract tree labels; {entropy} retained-state cover controls')
