"""Finite controls for group translation and layer-relabel amplification.
These are combinatorial controls, not a circuit lower bound or native proof.
"""
from itertools import permutations, product
from random import Random

def comp(a,b): return tuple(a[b[i]] for i in range(len(a)))
def inv(p): return tuple(p.index(i) for i in range(len(p)))
def path(ps,u=0):
    a=[u]
    for p in ps:a.append(p[a[-1]])
    return tuple(a)
def transformed(ps, sigmas):
    s0=tuple(range(len(ps[0])))
    all_s=(s0,)+tuple(sigmas)
    return tuple(comp(comp(all_s[i+1],p),inv(all_s[i])) for i,p in enumerate(ps))
def main():
    relabels=0; shift_controls=0
    for w,k in ((2,4),(3,2),(4,1)):
        perms=tuple(permutations(range(w)))
        all_ps=list(product(perms,repeat=k))
        for ps in all_ps:
            observed=set()
            for sigma in product(perms,repeat=k):
                qs=transformed(ps,sigma);observed.add(qs)
                orig=path(ps);new=path(qs)
                assert new[0]==orig[0]
                for i in range(1,k+1):assert inv(sigma[i-1])[new[i]]==orig[i]
                relabels+=1
            assert len(observed)==len(all_ps)
    rng=Random(863)
    for q,n in ((2,6),(3,4),(5,3)):
        inputs=list(product(range(q),repeat=n))
        for trial in range(25):
            good=set(rng.sample(inputs,max(1,len(inputs)//4)))
            # Exhaustive translate family covers every input if acceptance set nonempty.
            for x in inputs:
                for mask in inputs:
                    y=tuple((a+b)%q for a,b in zip(x,mask))
                    if y in good:
                        assert (sum(y)-sum(mask))%q==sum(x)%q
                        break
                else:raise AssertionError('missing valid shift')
                shift_controls+=1
    print(f'G863: {relabels} exact bijective transformed path controls; {shift_controls} partial-residue shift recovery controls PASS')
if __name__=='__main__':main()
