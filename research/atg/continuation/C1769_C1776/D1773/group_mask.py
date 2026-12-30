"""Small genuine marked raw discrete-log relation fixture, no hardness test."""
from pathlib import Path
import importlib.util,sys,itertools
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1773pinned",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
mod=23;g=2;r=11;d=(r-1).bit_length()
def bits(x):return tuple((x>>i)&1 for i in reversed(range(d)))
def raw(y):
    # Exact tiny truth-table Cook substitute: exclude every invalid exponent.
    C=[]
    for v in range(2**d):
        if v>=r or pow(g,v,mod)!=y:
            C.append(tuple((i,1-b) for i,b in enumerate(bits(v))))
    return A.encode(tuple(C))
def good(F,x):return A.verify(F,A.mark(bits(x)))
groups={y:raw(y) for y in (pow(g,x,mod) for x in range(r))}
pairs=projections=truth=0;minus={};plus={}
for x in range(r):
    z=pow(g,x,mod);J=groups[z]
    for b in range(r):
        a=(x-b)%r;y=pow(g,a,mod);F=groups[y]
        assert y*pow(g,b,mod)%mod==z
        assert good(F,a) and good(J,(a+b)%r)
        minus[(z,y,b)]=minus.get((z,y,b),0)+1
        plus[(z,y,a)]=plus.get((z,y,a),0)+1
        # Every genuine F marked witness projects to J via public b.
        for u in range(2**d):
            if good(F,u):
                assert u<r and good(J,(u+b)%r);projections+=1
        pairs+=1
for y,F in groups.items():
    for a in range(2**d):
        assert good(F,a)==(a<r and pow(g,a,mod)==y);truth+=1
# Both marginals equal their efficient challenge simulations.
assert minus=={(z,(z*pow(pow(g,b,mod),-1,mod))%mod,b):1 for z in groups for b in range(r)}
assert plus=={(z,pow(g,a,mod),a):1 for z in groups for a in range(r)}
print(dict(actual_mask_pairs=pairs,genuine_marked_witness_projections=projections,raw_truth_checks=truth,
           exact_marginals=True,tiny_group_fixture_no_hardness_test=True))
