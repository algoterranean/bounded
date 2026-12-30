from pathlib import Path
from itertools import product
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q,N,Pack=P.Q,P.N,P.P

def activation(n):return min(12,max(0,(n+2).bit_length()-1))
# Finite approximations to actual infinite P-deciders (explicit arithmetic).
D=[lambda n,i=i:n%(i+2)==0 for i in range(12)]
def immune_prefix(cap):
    met=set();excluded=[]
    for n in range(1,cap+1):
        new=[i for i in range(activation(n))if i not in met and D[i](n)]
        if new:met.update(new);excluded.append(n)
        assert len(excluded)<=activation(n)
    return set(excluded),met
exc,met=immune_prefix(2**14);assert len(met)==12
assert all(any(D[i](x)for x in exc)for i in met)
print('finite activated immunity scan exclusions',len(exc),'met rows',len(met),'length',2**14,flush=True)

# Uniform avoidable overapproximations with finite missed-row exceptions.
rng=random.Random(2354);checks=0
for _ in range(120):
    A=[];B=[];e=[]
    for j in range(8):
        a={rng.randrange(1,65)for _ in range(rng.randrange(10))}
        missed=set(list(a)[:rng.randrange(len(a)+1)])
        b=(a-missed)|{rng.randrange(1,65)for _ in range(5)}
        A.append(a);B.append(b);e.append(len(a-b))
    chosen=[];i=0
    for n in range(1,200):
        if i>=len(A):break
        if n not in set.union(set(),*B[:i+1]):chosen.append(n);i+=1
    assert len(chosen)==8
    for j,a in enumerate(A):assert len(a.intersection(chosen))<=j+e[j];checks+=1
print('finite parameter-paid avoidable superset count checks',checks,flush=True)

# Toy arithmetic certificate enumeration for a genuine selected mask.
# Each context has exact residue image 0..3 (C=1/2 at p=2), and
# verifier accepts one actual certified finite P subset of a larger mask.
# This is not a universal short proof of QP computation.
M=14;mask={n for n in range(1,M+1)if n not in exc};target={n for n in mask if n%2==1}
def verify_cert(n,z):return n in target and z==n%4
actualT={n for n in range(1,M+1)if any(verify_cert(n,z)for z in range(4))}
assert actualT==target and actualT<=mask
print('enumerated residue membership subset',sorted(actualT),'ambient clipped mask',sorted(mask),flush=True)

# Actual native membership DFA over unary word 1^s; complete physical
# packed histories for all consecutive lengths incl negative answers.
# Fixed finite fixture code, not a generic native FP compiler proof.
def membership_code(Tset,M):
    # live 0 begin, 1..M+1 count 0..M, M+2 overflow
    q=M+3;rs=[]
    for state in range(q):
      for a in range(4):
        if state==0:dest,im=(1,2)if a==0 else (q+1,1)
        elif state==M+2:dest,im=(q+1,1)
        elif a==2:dest,im=(state+1,2)
        elif a==3:dest,im=(q if state-1 in Tset else q+1),1
        else:dest,im=(q+1,1)
        row=N.Row(dest,(0,)*5+(im,)+(1,)*5);rs.extend([row]*243)
    rs=tuple(rs);E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
    return E,(q,rs)
E,ep=membership_code(actualT,M);q,rs=ep;records=[];nbytes=0
for s in range(1,M+1):
    raw=(1,)*s;F=Q.mark(raw);machine=N.Machine(raw,5,q,lambda st,a,w:rs[N.scan_index(st,a,w)]);rows=[Pack.snap(machine)]
    while machine.s<q:machine.step();rows.append(Pack.snap(machine))
    yes=machine.s==q;assert yes==(s in actualT)
    rec=Pack.build(E,raw,rows,2,None);assert Pack.check_trace(E,F,rec.t,rec.trace,yes,ep) and Pack.check_clock(s,rec.t,rec.d,rec.clock)
    assert not Pack.check_trace(E,F,rec.t,rec.trace,not yes,ep)
    records.append((s,yes,rec));nbytes+=len(rec.trace)+len(rec.clock)
assert [s for s,_,_ in records]==list(range(1,M+1))
assert [s for s,yes,_ in records if yes]==sorted(actualT)
# Finite record-high permit check with genuine membership verdicts and a
# synthetic bounded learner progress (not a real universal R learner).
K=[0,1,3,2,4,1,5,3,6,2,7,4,8,3]
permitted=[]
for s,yes,_ in records:
    if yes and all(K[s-1]>K[t-1]for t,y,_ in records[:s-1]if y):permitted.append(s)
assert permitted and all(n in actualT for n in permitted)
print('complete actual native consecutive membership histories',len(records),'trace+clock bits',nbytes,'permit records',permitted,flush=True)

# Genuine historical Q against actual SAT query, separately from membership
# proof. Ambient-positive F0 receives NO, good local invalid challenge passes;
# ambient true witness is not a valid local-negative reply. F1 actual YES.
F0=P.enc((((0,0),),));F1=P.enc((((0,1),),));E,ep,u=P.compile_portfolio(((1,),))
z,h,_=P.run_portfolio(E,ep,u,((1,),),F0);assert h is None and Q.qcheck(E,u,F0,Q.mark((1,)),z,ep)
assert Q.val(F0,Q.mark((0,))) and not Q.qcheck(E,u,F0,Q.mark((0,)),z,ep)
z1,h,_=P.run_portfolio(E,ep,u,((1,),),F1);assert h==(1,) and Q.qcheck(E,u,F1,Q.mark((1,)),z1,ep)
print('separate genuine native Q local NO/YES packets',len(z),len(z1),flush=True)
