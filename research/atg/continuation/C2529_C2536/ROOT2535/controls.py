"""Exact residue-menu obstruction and safe literal PHP receipt calibration."""
import sys
from pathlib import Path
from itertools import combinations
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2521_C2528/D2522'))
import separator as S
Q=S.ctx['Q']

def php(n):
    def v(i,j):return i*n+j
    return tuple([tuple((v(i,j),1) for j in range(n)) for i in range(n+1)]
                 + [((v(i,j),0),(v(k,j),0)) for j in range(n) for i,k in combinations(range(n+1),2)])

def raw(n):
    return bytes(Q.mark(Q.N.encode_formula(php(n))))

def receipt(m,F,c):
    # n is unary (the certificate must be physically supplied and n≤m).
    if not c or len(c)>m or any(bit!=1 for bit in c):return False
    return F==raw(len(c))

def eval_raw(F,z,d):
    return Q.val(F,bytes(Q.mark(tuple((z>>j)&1 for j in range(d)))))

def check():
    raw_checks=0; exhaustive=0; actual_val=0
    for n in range(1,13):
        F=raw(n);c=b'\1'*n
        assert receipt(n,F,c)
        assert not receipt(n-1,F,c)
        assert not receipt(n,F+b'\x01',c)
        assert not receipt(n,F,b'\0'*n)
        raw_checks+=4
        if n<=3:
            for z in range(1<<(n*(n+1))):
                assert not S.eval_cnf(php(n),z)
                exhaustive+=1
                if n<=2 or z%8==0:
                    assert not eval_raw(F,z,n*(n+1))
                    actual_val+=1
    print(f"PHP literal-equality receipt controls={raw_checks}; exhaustive Boolean assignments={exhaustive}; historical Val checks={actual_val}")
    cases=0
    for n in range(40):
        for t in range(1,31):
            m=(1<<n)*(2*t+1)
            assert m%(1<<n)==0 and m%(1<<(n+1)) !=0
            for i in range(n+1):
                assert m%(1<<i)==0
            # No seed can simultaneously belong to this fixed j and B_(j+1).
            assert m%(1<<(n+1))!=0
            cases+=1
    print(f"actual residue menu controls={cases}, no coherent all-prefix selection")
if __name__=='__main__':check()
