"""Exact finite controls for PI-9, PI-11 and the packing in E9. No external dependencies."""
from fractions import Fraction as Q
from itertools import product
import json, math

def batches():
    # A singleton, a complement of equality, and a 4-cycle. All are biregular.
    dims = [2, 3, 4]
    outcomes = list(product(*(range(n) for n in dims)))
    def mask(x, y):
        return int(x[0]==y[0]) + 2*(x[1]!=y[1]) + 4*((x[2]-y[2])%4<2)
    ps = [Q(1,2), Q(2,3), Q(1,2)]
    tests = 0
    for pattern in range(256):
        def good(m): return (pattern >> m) & 1
        if any(good(i)>good(i|j) for i in range(8) for j in range(8)):
            continue
        g = sum(good(m)*math.prod(p if m>>i&1 else 1-p for i,p in enumerate(ps)) for m in range(8))
        arr = [[good(mask(x,y)) for y in outcomes] for x in outcomes]
        assert all(Q(sum(row),len(outcomes))==g for row in arr+list(zip(*arr)))
        tests+=1
    assert tests==20
    return {'up_sets':tests,'joint_inputs':len(outcomes),'entries':tests*len(outcomes)**2}

def geometry():
    inequalities=0
    for numerators in product(range(9),repeat=4):
        # v_i=(a_i/4)^2, use common denominator 16
        u=sum(min(16,a*a) for a in numerators)
        for r in range(1,7):
            assert sum(numerators)**2 >= (2*r+1)*u-16*r*(r+1)
            inequalities+=1
    cases=0
    misses=[]
    for n in [144,151,256,399,512,703,1024,1600]:
        for m in [math.isqrt(n**3-1)+1,math.isqrt(n**3//2),math.isqrt(n**3//4),math.isqrt(n**3//10)]:
            x=min(Q(1),Q(m*m,n**3))
            r=math.isqrt(x.denominator//x.numerator)
            mix=(x-Q(1,(r+1)**2))/(Q(1,r*r)-Q(1,(r+1)**2))
            k=int(n*mix/(r*r)); l=int(n*(1-mix)/(r+1)**2)
            assert (k+l)*n*n<=m*m and k*r+l*(r+1)<=n and k*r*r+l*(r+1)**2<=n
            target=(1+r*(r+1)*x)/(2*r+1)
            assert 0<=target-Q(k*r+l*(r+1),n)<=Q(2*r+1,n)
            p=(m+1)//2
            groups=[1]*p
            for i in range((m-p)//2): groups[i]+=2
            groups[-1]+=(m-p)%2
            assert sum(groups)==m and 2*p-2<m
            counts={a:groups.count(a) for a in set(groups)}
            # Fill greedily by nonunit area, then by singletons.
            areas={a*b:0 for a in counts for b in counts}
            for i in counts:
                for j in counts:
                    areas[i*j]+=counts[i]*counts[j]
            unit=areas.pop(1)
            remaining=n*n
            free=k+l
            for area,count in sorted(areas.items(),reverse=True):
                while count and remaining:
                    if free<area:
                        remaining-=1
                        unit-=free
                        free=k+l
                        continue
                    batch=min(count,free//area)
                    count-=batch
                    free-=batch*area
            if unit < (free+(remaining-1)*(k+l) if remaining else 0):
                # These small cases lie outside the sufficient unit-reserve condition.
                assert counts[1]**2 < 16*n*n and x<1
                misses.append([n,m])
                continue
            cases+=1
    return {'caps':inequalities,'bin_packings':cases,'small_greedy_misses':misses}

if __name__=='__main__':
    print(json.dumps({'PI-9':batches(),'PI-11':geometry()},indent=2))

