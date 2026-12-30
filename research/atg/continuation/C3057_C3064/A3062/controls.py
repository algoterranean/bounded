"""Actual fixed arithmetic relation CNF with explicit gate history.
Each template supplies integer values, then exact derived local bits."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def build(m):
    w=2*m+5; F=[]; gates=[]; nv=2*w
    def gate(a,b,f):
        nonlocal nv
        c=nv;nv+=1;gates.append((a,b,c,f))
        for x,y in product((0,1),repeat=2):
            F.append([(a,not x),(b,not y),(c,bool(f(x,y)))])
        return c
    xor=lambda a,b:a^b
    AND=lambda a,b:a&b
    OR=lambda a,b:a|b
    # one zero constant wire, carry chain
    carry=nv;nv+=1;F.append([(carry,False)])
    out=[]
    for i in range(w):
        t=gate(i,w+i,xor)
        out.append(gate(t,carry,xor))
        carry=gate(gate(i,w+i,AND),gate(t,carry,AND),OR)
    target=3**m+2**m
    for i,z in enumerate(out):F.append([(z,bool(target>>i&1))])
    F.append([(carry,False)])
    raw=N.encode_formula(F)
    def assignment(y,z):
        assert 0<=y<2**w and 0<=z<2**w
        bits=[(y>>i)&1 for i in range(w)]+[(z>>i)&1 for i in range(w)]+[0]
        for a,b,c,f in gates:
            assert c==len(bits);bits.append(f(bits[a],bits[b]))
        return bits
    return raw,assignment
checks=0; hits=[[] for _ in range(4)]
for m in range(4,11):
    F,assign=build(m)
    pts=[(2**m,3**m),(2**m+(m-4)*(m-7),3**m),
         (2*2**m,3**m-32),(2**m+3**m,0)]
    for j,(y,z) in enumerate(pts):
        W=assign(y,z)
        ok=N.raw_verify(F,W)
        assert ok==(y+z==2**m+3**m)
        checks+=1
        if ok:hits[j].append(m)
        bad=W[:];bad[-1]^=1
        assert not N.raw_verify(F,bad);checks+=1
assert hits[1]==[4,7] and hits[2]==[5]
assert hits[0]==hits[3]==list(range(4,11))
print('native sum gate Val checks',checks,'actual hit sets',hits,'polynomial sparse bound 2, exponential bound 1')
