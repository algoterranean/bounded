from pathlib import Path
import sys,random
from itertools import product
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C1201'))
import native_wrapper1130 as N
def witnesses(F,w):
    return [a for a in product((0,1),repeat=w) if N.raw_verify(F,a)]
def literal_unit(k,v):return N.encode_formula([[(k,bool(v))]])
def greedy(F,w,answer):
    Q=F;out=[];lengths=[]
    for k in range(w):
        child=Q+literal_unit(k,False);lengths.append(len(child))
        v=0 if answer(child,w) else 1
        Q=Q+literal_unit(k,v);out.append(v)
    return tuple(out),lengths
if __name__=='__main__':
    rng=random.Random(3367);count=0;check=0;good=0;outside=0
    for w in range(1,5):
        for z in range(24):
            # planted assignment, make sure largest name appears.
            plant=tuple(rng.randrange(2)for _ in range(w))
            clauses=[[(w-1,bool(plant[w-1]))]]
            for _ in range(1+z%4):
                k=rng.randrange(w);c=[(k,bool(plant[k]))]
                c += [(rng.randrange(w),bool(rng.randrange(2)))for _ in range(z%3)]
                clauses.append(c)
            F=N.encode_formula(clauses);assert N.raw_verify(F,plant)
            a=len(F);upper=a+3*w*(w+4)
            calls=[]
            def oracle(Q,width):
                calls.append(Q)
                if a<=len(Q)<=upper:return bool(witnesses(Q,width))
                return False
            out,lengths=greedy(F,w,oracle)
            assert N.raw_verify(F,out) and all(a<=len(Q)<=upper for Q in calls)
            assert max(lengths)<= (len(F)+2)**4
            count+=1;check+=len(calls);good+=1
            # demonstrate actual danger if correct-window guarantee is missing:
            # on forced all-negative formula false answers always choose ones.
            B=N.encode_formula([[(k,False)]for k in range(w)])
            t,_=greedy(B,w,lambda Q,width:False)
            assert not N.raw_verify(B,t);outside+=1
    print('literal raw robust-window greedy',count,'actual child queries',check,'valid outputs',good,'outside-window failures',outside)
    # numeric window calibration; all selector lengths within polynomial envelope.
    for a in (2,3,10,31,128):
        for k in range(1,7):
            for n in (a,a**k):
                assert n+3*n*(n+4)<=(n+2)**4<=n**8<=a**(8*k)
    print('window bound controls',60)
    # Exact canonical parameter bounds; no actual giant words allocated.
    c=0
    for ell in range(1,17):
        for r in (2,3,5):
            for s in (1,2,3):
                for C in (1,5):
                    m=ell**r;p=2**ell
                    n=C*(m+2)**s+24*p+2
                    K=C+(r+2)*s+7
                    assert n**ell<=2**(K*ell**2)
                    c+=1
    print('canonical subexp-OWF parameter arithmetic',c)
