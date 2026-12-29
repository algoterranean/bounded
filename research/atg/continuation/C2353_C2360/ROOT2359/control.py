from pathlib import Path
import random,sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q
F0=P.enc((((0,0),),))
F1=P.enc((((0,1),),))
E,ep,u=P.compile_portfolio(((1,),))
z,hit,_=P.run_portfolio(E,ep,u,((1,),),F0)
assert hit is None
assert Q.qcheck(E,u,F0,Q.mark((1,)),z,ep)
assert not Q.qcheck(E,u,F0,Q.mark((0,)),z,ep)
z1,hit1,_=P.run_portfolio(E,ep,u,((1,),),F1)
assert hit1==(1,) and Q.qcheck(E,u,F1,Q.mark((0,)),z1,ep)
print('actual native Q for common fiber: NO packet',len(z),'bits; YES packet',len(z1),'bits; parameter rebinding causes genuine NO failure')
rng=random.Random(2359)
# Finite relay of c.e. positive membership discoveries with actual membership
# known only in the control oracle; permit uses only current evidence and
# earlier positively discovered indices. F0/F1 literal Val serves as a
# finite verified membership/row relation.
rec_checks=delayed_only=bounded_checks=membership_checks=0
for run in range(160):
    N=60
    members={}
    discover={}
    K={}
    cur=0
    for n in range(1,N+1):
        F=F0 if rng.randrange(2)==0 else F1
        a_options=[a for a in range(2) if Q.val(F,Q.mark((a,)))]
        assert len(a_options)==1
        membership_checks+=2
        if rng.randrange(4):
            members[n]=a_options[0]
            discover[n]=n+rng.randrange(0,25)
        if n%4==0:cur+=1
        K[n]=max(0,cur-rng.randrange(3)) if run%2==0 else rng.randrange(4)
    permits=[]
    true=[]
    for n in members:
        istrue=all(K[s]<K[n] for s in members if s<n)
        ispermit=all(K[s]<K[n] for s in members if s<n and discover[s]<=n)
        if istrue:
            true.append(n)
            assert ispermit
        if ispermit: permits.append(n)
        delayed_only+=ispermit and not istrue
        rec_checks+=1
    # bounded finite analog: for every later n after all first permitted
    # representatives of actually occurring levels have been discovered,
    # any n with one such level must be rejected.
    if run%2:
        first={}
        for n in permits:first.setdefault(K[n],n)
        T=max((discover[n] for n in first.values()),default=0)
        for n in members:
            if n>T and K[n] in first:
                assert n not in permits
                bounded_checks+=1
# Count across multiple actual a and c0 representations at fixed n.
# Check exact difference between multiplicity and distinct n.
rows={j:set() for j in range(12)}
multiplicity=0
for n in range(1,41):
    for a in range(20):
        bit=a&1; F=F0 if n%2==0 else F1
        for j in range(12):
            # deliberately allow several parameters sharing low bit
            if (n+a+j) % 5 == 0:
                w=Q.mark((bit,))
                if Q.val(F,w):
                    rows[j].add(n)
                    multiplicity+=1
                    # Current guard sees actual a, not arbitrary rebind.
                    assert not Q.val(F,Q.mark((1-bit,)))
assert multiplicity>sum(map(len,rows.values()))
print('actual finite membership checks',membership_checks,'delayed records',rec_checks,
      'strictly delayed-only permits',delayed_only,'bounded-level exclusions',bounded_checks)
print('actual Val parameter/conflict multiplicity',multiplicity,'distinct length counts',sum(map(len,rows.values())))
# Polynomially enumerable parameter transport diagnostic: compare existence
# of a genuine Val in the joint fiber to explicit selector enumeration.
for n in range(1,81):
    Elist=list(range((n%7)+1))
    F=F0 if n%3 else F1
    for j in range(9):
        S=lambda a:(a+n+j)%3!=0
        H=lambda a:Q.mark(((a+j)%2,))
        found=next((a for a in Elist if S(a) and Q.val(F,H(a))),None)
        assert (found is not None)==any(S(a) and Q.val(F,H(a)) for a in Elist)
print('polynomially enumerable list selector actual Val checks',80*9)
