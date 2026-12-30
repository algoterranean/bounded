from pathlib import Path
import sys,random
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'C2273_C2280/D2274'))
from localslice import Q,N,C,basis,system,repair,balanced,makeRaw,dotcols
from hit import tapes,weighted_tapes
from itertools import product
rng=random.Random(2282)
biaschecks=hits=0
for m in range(1,8):
    for s in range(0,min(3,m)+1):
        ws,q=weighted_tapes(m,s)
        ints=[sum(b<<i for i,b in enumerate(w)) for w in ws]
        for a in range(1,1<<m):
            # Character sum over uniform field pair.
            signed=sum((-1 if (a&w).bit_count()&1 else 1) for w in ints)
            assert abs(signed)<=q*(m-1);biaschecks+=1
        for _ in range(12):
            true=rng.randrange(1<<m)
            eq=[(a,(a&true).bit_count()&1) for a in (rng.randrange(1<<m) for i in range(s))]
            assert any(all((a&w).bit_count()&1==b for a,b in eq) for w in ints)
            hits+=1
print('exact finite-field character checks',biaschecks,'actual affine plan hitting checks',hits)
# Large public repair with rank1 local plan, no random tape and no global
# E point. All local raw formulas use real historical Val.
h=5;t=2;m=h*(2*t+3);r=h*t+h-1;e=h
R=[0]*m;E=[0]*m;cs=[];leaves=[];aa=[];rb=0
for g in range(h):
    a0=g*(2*t+3);xs=range(a0,a0+t);ys=range(a0+t,a0+2*t);z=a0+2*t;q=z+1;a=q+1
    leaves.append(tuple(range(a0,a0+2*t+3)));aa.append(a);E[q]=1<<g
    cs.append(((z,1),))
    for i,(x,y) in enumerate(zip(xs,ys)):
        R[x]=R[y]=1<<(g*t+i);cs.append(((q,g&1),(x,1)))
for g in range(h-1):
    bit=1<<(h*t+g);R[aa[g]]^=bit;R[aa[g+1]]^=bit;rb^=bit
    cs.append(((aa[g],1),(aa[g+1],1)))
F=makeRaw(m,cs);T=tapes(m,1)
w,stats=repair(F,R,rb,r,E,e,balanced(leaves),T,3,1)
assert w is not None and Q.val(F,w) and dotcols(R,Q.unmark(w))==rb
print('actual deterministic column-free tree',m,'variables, hit-only tape count',len(T),stats)
# Genuine native trie fixture. Build literal table using repaired
# ordinary Val words rather than brute-force answers. Schedule may
# inspect actual E and prior full Q; duplicate returns exact first owner.
src=ROOT/'C2273_C2280/ROOT2279/control.py';env={'__file__':str(src)}
exec(src.read_text().split('rng=random.Random(2279)')[0],env)
compile_trie,run=env['compile_trie'],env['run']
def sat_raw(C0,n):
    return bytes(Q.mark(N.encode_formula(tuple(C0)+tuple(((i,0),(i,1)) for i in range(n)))))
def detrepair(F,n):
    return repair(F,(0,)*n,0,0,(0,)*n,0,balanced([(i,) for i in range(n)]),tapes(n,1),3,0)[0]
F0=sat_raw([((0,1),)],1)
F1=sat_raw([((0,0),)],1)
F2=sat_raw([((0,1),),((0,0),)],1)
W={F:detrepair(F,1) for F in (F0,F1,F2)}
assert W[F0] and W[F1] and W[F2] is None
Fs={tuple(Q.unmark(F)):(None if w is None else tuple(Q.unmark(w))) for F,w in W.items()}
EC,q,rs=compile_trie(Fs)
clock=Q.mark((1,));ep=(q,rs);P=Q.P
# Code-derived first selection, then genuine previous record-dependent
# schedule picks an opposite positive, a negative and revisits first.
first=(F0,F1)[sum(EC)%2];other=F1 if first==F0 else F0
seen={};records=0;packbits=0;seq=[]
for j in range(4):
    if j==0:Fk=first;challenge=b''
    elif j==1:
        assert Q.fields(seq[-1][1])[1]==b'\x01'
        Fk=other;challenge=b''
    elif j==2:
        assert Q.decode(EC,seq[-1][0],clock,seq[-1][1],ep).yes
        Fk=F2;challenge=Q.mark((1,))
    else:
        assert Q.fields(seq[-1][1])[1]==b'\x00'
        Fk=seq[0][0];challenge=W[Fk]
    if Fk not in seen:
        hist=run(tuple(Q.unmark(Fk)),q,rs)
        z=bytes(Q.packet(P.build(EC,Q.unmark(Fk),hist,1,None if W[Fk] is None else Q.unmark(W[Fk]))))
        seen[Fk]=z;records+=1;packbits+=len(z)
    z=seen[Fk]
    assert Q.qcheck(EC,clock,Fk,challenge,z,ep)
    seq.append((Fk,z))
assert seq[0]==seq[-1] and Q.val(seq[-1][0],W[seq[-1][0]])
print('actual code/history-sensitive causal trie records',records,'passes',len(seq),'repeated key equal record Fresh valid challenge','packet bits',packbits)
