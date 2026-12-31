"""Native finite roster boundary with independent finite-state no-path cert.
This is not a proof of general NE=coNE or EF nonoptimality."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3473_C3480/R3477'),str(R/'C2537_C2544/D2538')]
from producer import *
import ef_signed as EF

def raw_of(f):return mark(N.encode_formula([tuple((abs(p)-1,p>0)for p in sorted(C))for C in f]))
Y=raw_of([(1,)])
N0=raw_of([(1,),(-1,)])
dead=raw_of([(-1,),(-2,)])
p0,_,_=produce(N0);ef=EF.convert(N0,p0[1:]);assert EF.check_ef(N0,ef)
roster=(bytes([1,1,1]),bytes([0])+ef)
def accept(F,p):
    return p[0]==1 and p[-1]==1 and N.raw_verify(F[:-1],p[1:-1]) or p[0]==0 and EF.check_ef(F,p[1:])
# Compact canonical pair codec with fixed polynomial index width 3(m+1).
def encode(n,j):
    m=n.bit_length();assert m and 0<=j<1<<(3*(m+1))
    return tuple([1]*m+[0]+[(n>>i)&1 for i in range(m)]+[(j>>i)&1 for i in range(3*(m+1))])
def decode(x):
    try:m=x.index(0)
    except ValueError:return None
    if m==0 or len(x)!=m+1+m+3*(m+1):return None
    n=sum(b<<i for i,b in enumerate(x[m+1:2*m+1]))
    j=sum(b<<i for i,b in enumerate(x[2*m+1:]))
    if n.bit_length()!=m:return None
    return n,j
codec=0
for n in range(1,513):
    for j in (0,1,n,n*n):
        x=encode(n,j);assert decode(x)==(n,j)
        assert decode(x[:-1])is None;codec+=1

# Transition relation uses actual checked replies on source formulas.
# Prior to stop each state has one valid answer; at stop the reached
# state is blocked but its opposite still has a genuine continuation.
def game(stop):
    reached=0
    for i in range(stop):
        b=(reached+i)%2
        reached ^= b
    def F(i,s):
        if i==stop and s==reached:return dead
        return (Y,N0)[(s+i)%2]
    E={(i,s,b,t):bool(accept(F(i,s),roster[b]) and t==s^b)
       for i,s,b,t in product(range(stop+3),(0,1),(0,1),(0,1))}
    return E

# Literal guarded transition CNF; no circuit equivalence shortcut.
# Variables s_i=2i+1 and b_i=2i+2. Every invalid local assignment
# contributes exactly its blocker.
def pathraw(E,j):
    C=[(-1,)]
    for i in range(j):
        for s,b,t in product((0,1),repeat=3):
            if not E[i,s,b,t]:
                C.append(tuple(-p if v else p for p,v in zip((2*i+1,2*i+2,2*i+3),(s,b,t))))
    # Preserve literal order of the Lean pathCNF blocker grammar.
    return mark(N.encode_formula([tuple((abs(p)-1,p>0)for p in row)for row in C]))
def nextmask(E,i,mask):
    return sum(1<<t for t in (0,1)if any(mask>>s&1 and E[i,s,b,t] for s,b in product((0,1),repeat=2)))
def certify(E,j):
    masks=[1]
    for i in range(j):masks.append(nextmask(E,i,masks[-1]))
    return masks
# Independent no-path cert verifier; exact raw source identity plus
# subset closure, initial state included, final mask empty.
def check_cut(E,j,raw,masks):
    if raw!=pathraw(E,j)or len(masks)!=j+1 or any(not 0<=z<4 for z in masks):return False
    if not(masks[0]&1)or masks[-1]!=0:return False
    return all(nextmask(E,i,masks[i])&~masks[i+1]==0 for i in range(j))

cases=rows=validrows=certs=bad=certbits=rawbits=0
for stop in range(5):
    E=game(stop)
    for j in range(1,stop+2):
        raw=pathraw(E,j);masks=certify(E,j)
        # All physical valuation rows exactly match the actual transition
        # predicate under the original historical Val checker.
        for x in product((0,1),repeat=2*j+1):
            ok=not x[0] and all(E[i,x[2*i],x[2*i+1],x[2*i+2]]for i in range(j))
            assert N.raw_verify(raw[:-1],x)==ok
            rows+=1;validrows+=ok
        cert=check_cut(E,j,raw,masks)
        assert cert==(j==stop+1)
        if cert:
            certs+=1;certbits+=2*len(masks);rawbits+=len(raw)
            badmask=masks.copy();badmask[0]=0
            assert not check_cut(E,j,raw,badmask);bad+=1
            badmask=masks.copy();badmask[-1]=1
            assert not check_cut(E,j,raw,badmask);bad+=1
            assert not check_cut(E,j,raw[:-1],masks);bad+=1
            if stop==3:
                packet,_,_=produce(raw)
                assert not packet[0] and check_er_native(raw,packet[1:])
                Path(__file__).with_name("sample.raw.bits").write_bytes(raw)
                Path(__file__).with_name("sample.er.bits").write_bytes(packet[1:])
        cases+=1
print("canonical compact pairs",codec,"actual raw path instances",cases,"truth rows",rows,"valid rows",validrows)
print("independent finite DP boundary certificates",certs,"tamper rejections",bad,"certificate mask bits",certbits,"raw bits",rawbits)
print("actual roster dead formula has genuine omitted witness",N.raw_verify(dead[:-1],(0,0)))
