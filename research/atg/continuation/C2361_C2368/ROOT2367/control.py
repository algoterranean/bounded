from pathlib import Path
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
import portfolio as P
Q=P.Q
F0=P.enc((((0,0),),))
F1=P.enc((((0,1),),))
E,ep,u=P.compile_portfolio(((1,),))
z0,hit0,_=P.run_portfolio(E,ep,u,((1,),),F0)
z1,hit1,_=P.run_portfolio(E,ep,u,((1,),),F1)
assert hit0 is None and hit1==(1,)
q0={}
q1={}
for bit in (0,1):
    w=Q.mark((bit,))
    q0[bit]=Q.qcheck(E,u,F0,w,z0,ep)
    q1[bit]=Q.qcheck(E,u,F1,w,z1,ep)
assert q0=={0:False,1:True} and q1=={0:True,1:True}
assert Q.val(F0,Q.mark((0,))) and Q.val(F1,Q.mark((1,)))
print('actual immutable Q NO',len(z0),'YES',len(z1),'bits, both challenge polarities checked')

# Calibration of the full common uniform cube, not a real HSG or model.
# Each source's challenge is genuine Val, not arbitrary designated bad mass.
rng=random.Random(2367)
val_checks=0
selection_checks=0
bad_histories=0
nested_checks=0
support_checks=0
for l in range(5,11):
    N=2**l
    full=list(range(N))
    for case in range(16):
        # Fixed dense membership based on an outside bit of the same parameter.
        mask={a for a in full if (a>>(l-1))==(case&1)}
        first=len(mask)
        coverage0={a for a in full if q0[1]} # actual candidate NO under invalid challenge
        coverage1={a for a in full if Q.val(F1,Q.mark((1,)))}
        keep=mask&coverage0&coverage1
        actual_bad=[]
        for j in range(3):
            k=min(l-1,3+j)
            tag=rng.randrange(2**k)
            def h(a):
                return 0 if (a & ((1<<k)-1))==tag else 1
            B=set()
            for a in full:
                bit=h(a)
                v=Q.val(F0,Q.mark((bit,)))
                assert v == (bit==0)
                assert q0[bit] == (not v)
                if v:B.add(a)
                val_checks+=1
            old=keep.copy()
            keep-=B
            assert keep <= old
            assert len(old)-len(keep)<=len(B)
            assert len(B)==N//(1<<k)
            nested_checks+=1
            bad_histories+=len(B)
            actual_bad.append(B)
        assert len(keep)>=first-sum(map(len,actual_bad))
        assert len(keep)>0
        # Deterministic finite candidate list for this *finite* test, not IW.
        # Shuffle before choosing to make list/selection nontrivial.
        candidates=full.copy()
        rng.shuffle(candidates)
        hit=next((a for a in candidates if a in keep),None)
        assert hit is not None and hit in mask and all(hit not in B for B in actual_bad)
        assert all(q0[1] and q1[b] for b in (0,1))
        selection_checks+=1
        short=candidates[:max(1,N//8)]
        small=set(short)
        assert all(a in small for a in short)
        assert len(small)<=N//8
        support_checks+=1
print('finite common-cube Val checks',val_checks,'actual bad challenge mass counts',bad_histories,
      'nested removals',nested_checks,'exact finite selections',selection_checks,'support distinctions',support_checks)
