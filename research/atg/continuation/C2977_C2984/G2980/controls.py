"""Actual gate-CNF divisor family, block-union quotient, native signed Q."""
from pathlib import Path
import itertools,math,collections
p=Path(__file__).resolve().parents[2]/'C2929_C2936/G2932/controls.py'
ctx={'__file__':str(p)}
exec(p.read_text().split('# Two-copy actual source relation')[0],ctx)
N,Q,packet,legal=(ctx[k] for k in ('N','Q','packet','legal'))
def subsets(blocks):
    return sorted(math.prod(v for v,b in zip(blocks,bs) if b)
                  for bs in itertools.product((0,1),repeat=len(blocks)))
# Nontrivial squarefree partition: exact divisor support of N=105, p*q=15.
allD=subsets((3,5,7));known=subsets((15,7))
assert allD==[1,3,5,7,15,21,35,105] and known==[1,7,15,105]
cnt=collections.Counter()
for a,b in itertools.product(allD,repeat=2):
    if a not in known or b not in known:
        assert any(math.gcd(x,15) in (3,5) for x in (a,b))
        cnt['split_tuple']+=1
    else:cnt['block_tuple']+=1
    assert 105%a==105%b==0
def lle(v,L):return tuple(bool((v>>i)&1) for i in range(L))
class Builder:
    def __init__(self,L,r):
        self.L=L;self.r=r;self.n=2*L*r;self.rows=[];self.ops=[]
        self.zero=self.const(False)
    def const(self,b):
        j=self.n;self.n+=1;self.rows.append([(j,b)]);self.ops.append((j,(),lambda:b));return j
    def gate(self,I,fun):
        j=self.n;self.n+=1
        for a in itertools.product((False,True),repeat=len(I)):
            self.rows.append([(i,not b) for i,b in zip(I,a)]+[(j,fun(*a))])
        self.ops.append((j,tuple(I),fun));return j
    def AND(self,a,b):return self.gate((a,b),lambda x,y:x and y)
    def XOR(self,a,b):return self.gate((a,b),lambda x,y:x^y)
    def OR(self,a,b):return self.gate((a,b),lambda x,y:x or y)
    def mult(self,a,b):
        L=self.L;W=2*L;z=self.zero;acc=[z]*W
        for j in range(L):
            row=[self.AND(x,b[j]) for x in a]
            row=[z]*j+row+[z]*(W-j-L)
            carry=z;out=[]
            for x,y in zip(acc,row):
                t=self.XOR(x,y);out.append(self.XOR(t,carry))
                carry=self.OR(self.AND(x,y),self.AND(t,carry))
            acc=out
        return acc
    def lift(self,ab):
        w=[v for a,b in ab for v in lle(a,self.L)+lle(b,self.L)]
        for j,I,g in self.ops:
            assert j==len(w);w.append(g(*(w[i] for i in I)))
        return tuple(w)
def build(n,L,targets):
    # Recoverable metadata for this small predicate subfamily: first bit is
    # predicate class target==3; remaining bits include actual N, width and
    # all target constants. All stored as tautological literal order.
    r=len(targets);B=Builder(L,r)
    for i,t in enumerate(targets):
        a=list(range(2*L*i,2*L*i+L));b=list(range(2*L*i+L,2*L*(i+1)))
        B.rows.extend([[(j,True) for j in a],[(j,True) for j in b]])
        prod=B.mult(a,b)
        B.rows.extend([[(j,v)] for j,v in zip(prod,lle(n,2*L))])
        B.rows.extend([[(j,v)] for j,v in zip(a,lle(t,L))])
    header=(targets[0]==3,)+lle(n,L)+lle(r,L)+tuple(v for t in targets for v in lle(t,L))
    meta=[[(0,not b),(0,b)] for b in header]
    return N.encode_formula(meta+B.rows),B,header
def parse_header(F,L,r):
    # Each two-literal tautology at variable 0 has exactly 24 raw bits.
    h=[]
    for i in range(1+L*(2+r)):
        block=F[24*i:24*(i+1)]
        h.append(block==N.encode_formula([[(0,False),(0,True)]]))
        assert block==N.encode_formula([[(0,not h[-1]),(0,h[-1])]])
    val=lambda bs:sum(int(b)<<j for j,b in enumerate(bs))
    n=val(h[1:1+L]);rr=val(h[1+L:1+2*L]);assert rr==r
    ts=tuple(val(h[1+2*L+i*L:1+2*L+(i+1)*L]) for i in range(r))
    expect,B,_=build(n,L,ts);assert expect==F
    return n,ts,B
def quotient(F,L,r,blocks):
    n,ts,B=parse_header(F,L,r);D=subsets(blocks);assert math.prod(blocks)==n
    for tup in itertools.product(D,repeat=r):
        w=B.lift([(a,n//a) for a in tup])
        if N.raw_verify(F,w):return w
    return None
# Genuine raw multiplication CNFs, fixed N=15 for physical Q efficiency.
# Predicate a=1 or a=3 distinguished by literal metadata; actual quotient
# decision computes YES and NO respectively, no access to hidden split.
ctx['code'],ctx['parsed']=ctx['literal_code']((0,1,1,1,1))
for t in (1,3):
    F,B,h=build(15,4,(t,));w=quotient(F,4,1,(15,))
    true=B.lift(((t,15//t),));assert N.raw_verify(F,true)
    if w is not None:
        assert t==1 and N.raw_verify(F,w)
        rec=packet(F,w);assert rec.yes and legal(F,rec,())
    else:
        assert t==3
        rec=packet(F)
        assert not rec.yes and legal(F,rec,()) and not legal(F,rec,true)
        cnt['physical_NO_split']+=1
        assert math.gcd(t,15) in (3,5)
    # Test actual multiplication gate extension on positive divisor and
    # incompatible selected a*b (not a text-level substitute).
    for a,b in [(t,15//t),(t,1),(0,0),(1,15),(5,3)]:
        lift=B.lift(((a,b),))
        assert N.raw_verify(F,lift)==(a>0 and b>0 and a*b==15 and a==t)
        cnt['native_Val']+=1
    cnt['physical_Q']+=1
    print('predicate a=',t,'actual raw bits',len(F),'gate variables',B.n,
          'quotient sign',w is not None,'elapsed',rec.t)
# Two-coordinate actual predicate over shared N; raw gate rows exact.
F,B,h=build(15,4,(1,3));w=quotient(F,4,2,(15,));assert w is None
true=B.lift(((1,15),(3,5)));assert N.raw_verify(F,true)
cnt['native_Val']+=1
print('two-coordinate physical raw bits',len(F),'valid hidden split',math.gcd(3,15))
print(dict(cnt))
