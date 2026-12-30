"""Independent tiny native proof projection and random numeric codec controls."""
import sys,random
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
from native_prefix import parse_raw, check_er_native, encode_proof
small=bytes([b for t in [0,2,4,5,1,0,3,4,5,1] for b in ((t>>2)&1,(t>>1)&1,t&1)]+[1])
proof=encode_proof([('s',0,1,1,[])],2)
assert check_er_native(small,proof)
w=2*len(small)+3
B=1<<(4*w);R=1<<(4*w*w)
idx=lambda l:2*abs(l)+int(l>0)
mask=lambda c:sum(1<<idx(x) for x in set(c))
pack=lambda fields,b:sum(a*b**j for j,a in enumerate(fields))
q=pack([mask(c) for c in parse_raw(small)],B)
metadata=(0,(1<<(2*w))+(idx(1)<<(3*w)),0,0)
init=pack((q,2,1,0,0,0,0),R)
row=pack((q+metadata[1]*B**2,3,1,*metadata),R)
project=lambda i,v,b,R:0 if i==0 else pack([(v//R**j)%R for j in range(3,7)],b)
assert project(0,init,B,R)==0
instr=project(1,row,B,R)
assert instr==pack(metadata,B) and instr<B**4
assert pack((q+((instr//B)%B)*B**2,3,1,*[(instr//B**j)%B for j in range(4)]),R)==row
print("actual opposite-unit proof: source checker, exact numeric compact projection, exact generated row PASS")
rng=random.Random(2618)
for j in range(512):
    w=rng.randint(1,16);B=1<<(4*w);R=1<<(4*w*w)
    metadata=[rng.randrange(B) for _ in range(4)]
    st=[rng.randrange(R) for _ in range(3)]
    r=pack(st+metadata,R)
    assert project(0,r,B,R)==0
    u=project(j+1,r,B,R)
    assert u==pack(metadata,B)<B**4
    assert [(u//B**k)%B for k in range(4)]==metadata
print("512 numeric projection codec trials PASS (not proof validity tests)")
