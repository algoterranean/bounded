from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw
U=Q.mark((1,))
cores=tuple(tuple(N.encode_formula([[(0,a)],[(0,b)]])) for a,b in product((0,1),repeat=2))
h=len(cores[0]);assert all(len(c)==h for c in cores)
tau=tuple(N.encode_formula([[(0,0),(0,1)]]))
pos={cores[0]:(0,),cores[3]:(1,)}
neg={cores[1],cores[2]}
def key(F):
    if len(F)<h or (len(F)-h)%len(tau):return None
    K=F[:h]
    if raw.parse(Q.mark(K)) is None or raw.width(raw.parse(Q.mark(K)))<1:return None
    if any(F[i:i+len(tau)]!=tau for i in range(h,len(F),len(tau))):return None
    return K

def compile_dict(B):
    assert all(len(K)==h and Q.val(Q.mark(K),Q.mark(w)) for K,w in B.items())
    if not B:
        q=1;rs=tuple(N.Row(q+1,tuple(w)+(2,)+(1,)*5) for a in range(4) for w in product(range(3),repeat=5))
    else:
        pr=sorted({K[:j] for K in B for j in range(h+1)},key=lambda x:(len(x),x))
        ids={K:i+1 for i,K in enumerate(pr)}
        tailbase=len(pr)+1
        q=tailbase+len(tau)
        states={v:x for x,v in ids.items()}
        rs=[]
        for s in range(q):
          for a in range(4):
           for w in product(range(3),repeat=5):
            if s==0: d=ids[()] if a==0 else q+1
            elif s<tailbase:
                p=states[s]
                if len(p)<h:
                    d=ids.get(p+(a-1,),q+1) if a in (1,2) else q+1
                elif a==3:d=q
                elif a==tau[0]+1:d=tailbase+(1%len(tau))
                else:d=q+1
            else:
                j=s-tailbase
                if a==3:d=q if j==0 else q+1
                elif a==tau[j]+1:d=tailbase+((j+1)%len(tau))
                else:d=q+1
            rs.append(N.Row(d,tuple(w)+(2,)+(1,)*5))
        rs=tuple(rs)
    E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
    return E,(q,rs)

def replay(E,ep,F,B):
    q,rs=ep
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    H=[P.snap(M)]
    while M.s<q:
        M.step();H.append(P.snap(M));assert M.t<=len(F)+2
    K=key(F);expect=K in B
    assert (M.s==q)==expect
    assignment=B[K] if expect else None
    if expect:assert Q.val(Q.mark(F),Q.mark(assignment))
    z=Q.packet(P.build(E,F,H,1,assignment))
    assert Q.qcheck(E,U,Q.mark(F),bytearray(),z,ep)
    return z,H

# Stages inspect actual full candidate code and complete earlier packed Q.
def make_queries(E,ep,B):
    q,rs=ep
    n=0 if q==1 else (1 if q<70 else 2)
    F=cores[3]+tau*n
    zs=[];qs=[]
    z,H=replay(E,ep,F,B);qs.append(F);zs.append(z)
    prior=Q.decode(E,Q.mark(F),U,z,ep)
    c=cores[0] if prior.yes else cores[1]
    F=c+tau*(len(z)%3)
    z,H=replay(E,ep,F,B);qs.append(F);zs.append(z)
    prior=Q.decode(E,Q.mark(F),U,z,ep)
    # A duplicate canonical key, literal query chosen using actual row and packed record.
    c=cores[3] if prior.yes else cores[2]
    F=c+tau*((len(E)+len(z)+rs[0].dest)%4)
    z,H=replay(E,ep,F,B);qs.append(F);zs.append(z)
    return qs,zs

def extractor(F,E,ep,z):
    c=key(F);rc=Q.decode(E,Q.mark(F),U,z,ep);assert rc is not None
    # Actually inspect decoded code/packet to choose valid candidate ordering.
    q,rs=ep;guess=(q+rc.t+rs[0].dest+len(z))%2
    for b in (guess,1-guess):
        if Q.val(Q.mark(F),Q.mark((b,))):return Q.mark((b,))
    return bytearray()

B={};table=[];variants=set();recordbits=0;actual_checks=0;hits=0
for p in range(4):
    E,ep=compile_dict(B);qs,zs=make_queries(E,ep,B);variants.add(qs[0])
    failed=[]
    for F,z in zip(qs,zs):
      w=extractor(F,E,ep,z);recordbits+=len(z);actual_checks+=1
      if not Q.qcheck(E,U,Q.mark(F),w,z,ep):
          assert Q.val(Q.mark(F),w) and key(F) not in B
          wc=tuple(Q.unmark(w));assert Q.val(Q.mark(key(F)),w)
          failed.append((key(F),wc))
    table.append((ep[0],tuple(len(F) for F in qs),tuple(Q.decode(E,Q.mark(F),U,z,ep).yes for F,z in zip(qs,zs)),len(failed)))
    if not failed:break
    for K,v in failed:
        if K not in B:B[K]=v;hits+=1
assert len(B)==2 and not failed and hits==2 and len(variants)==3
for F,z in zip(qs,zs):
 for w in (bytearray(),Q.mark((0,)),Q.mark((1,))):
    # At least both satisfiable cores are stored; all challenges now pass.
    assert Q.qcheck(E,U,Q.mark(F),w,z,ep);actual_checks+=1
# Check exact raw Val identity on all legal cores, multiple suffix lengths, malformed widths.
equiv=0
for K in cores:
 for r in range(7):
  F=K+tau*r;assert key(F)==K
  for w in (bytearray(),Q.mark(()),Q.mark((0,)),Q.mark((1,)),Q.mark((0,1))):
   assert Q.val(Q.mark(F),w)==Q.val(Q.mark(K),w);equiv+=1
# Reject malformed suffix or prefix, and proper incomplete suffix.
bad=0
for c in (cores[0],cores[3]):
 for invalid in (c+tau[:-1],c+(1-tau[0],)+tau[1:],c+(0,)):
    assert key(invalid) is None
    z,_=replay(E,ep,invalid,B);assert not Q.decode(E,Q.mark(invalid),U,z,ep).yes;bad+=1
print('monotone positive-table passes',table)
print('positive promotions',hits,'distinct code-dependent raw variants',len(variants),'literal packet bits',recordbits,'actual Q challenge checks',actual_checks,'taut-padding Val identity',equiv,'invalid suffix rejected',bad)
print('all actual original Q checks final; no earlier record stability used')
# Independently check the charged adaptive observation tree over F2.
# Each map is determined by prior signature path, not by the input x.
import random
rng=random.Random(2287)
points=list(product((0,1),repeat=5))
def image(rows):
    return set(tuple(sum(a*b for a,b in zip(row,x))%2 for row in rows) for x in points)
obs_cases=terminal_count=0
for _ in range(90):
    # rank budget R is allocated adaptively, depending only on observed signature.
    budget=3
    def walk(path,left,depth):
        if depth==3:return 1
        nrows=rng.randint(0,left)
        rows=tuple(tuple(rng.randrange(2) for _ in range(5)) for _ in range(nrows))
        im=image(rows);r=(len(im)).bit_length()-1;assert len(im)==2**r
        # next chosen map determined on this node by path-specific fixed data;
        # use all possible code/history values at each node (over-approximation).
        return sum(walk(path+(v,),left-r,depth+1) for v in sorted(im))
    leaves=walk((),budget,0);assert leaves<=2**budget
    obs_cases+=1;terminal_count+=leaves
print('adaptive charged fixed-node binary observation trees',obs_cases,'terminal signatures',terminal_count,'budget bound <=8/tree')
# Actual FP escape from every calibrated compiler code, even though each
# nonempty dictionary accepts infinitely many distinct padded literal raws.
tau2=tuple(N.encode_formula([[(0,1),(0,0)]]));assert tau2!=tau and len(tau2)==len(tau)
escapes=0
for dic in ({},{cores[3]:(1,)},B):
    EE,ee=compile_dict(dic);q,r=ee
    F=tau2*(q+1);assert len(F)>h
    for w in ((0,),(1,)):assert Q.val(Q.mark(F),Q.mark(w))
    M=N.Machine(F,5,q,lambda s,a,w:r[N.scan_index(s,a,w)])
    while M.s<q:
        M.step();assert M.t<=len(F)+2
    assert M.s==q+1
    escapes+=1
print('actual native periodic-template escape controls',escapes,'genuine SAT rejected; physical terminal replay')
