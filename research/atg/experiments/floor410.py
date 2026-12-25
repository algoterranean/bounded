"""PI194 actual native no-scan hard path controls (finite only)."""
import sys
from pathlib import Path
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import table,read_table,cnf,V,run
rng=Random(410)
h=int.bit_length
def u(n): return min((n+2)**2,1+h(h(h(n+2))))
cases=0
for W in (4,8,16,32):
    q=W*W
    for rep in range(10):
        k=min(W-1, max(1,h(h(h(W)))//2 + rep%2))
        ps=[]
        for j in range(k):
            p=list(range(W));rng.shuffle(p);ps.append(p)
        def trans(s,i,a,b):
            j,x=divmod(s,W)
            dest=(j+1)*W+ps[j][x] if j<k else q+1
            return dest,a,b,1,1,1,0
        code=table(q,trans); marked_len=len(code)+1
        qq,rules=read_table(code);assert qq==q
        # Check every actual row, including scan symbols that never occur on this run.
        for s in range(q):
            for i in range(4):
                for a in range(3):
                    for b in range(3):
                        assert tuple(rules[((s*4+i)*3+a)*3+b])==trans(s,i,a,b)
        endpoint=0
        for p in ps: endpoint=p[endpoint]
        for n in (marked_len,marked_len+1,marked_len*2,marked_len**2):
            assert u(n)>=k
            st=0
            for _ in range(k):st=rules[((st*4)*3)*3][0]
            assert st==k*W+endpoint and st<q
            assert rules[((st*4)*3)*3][0]==q+1
            assert ((st==k*W)==(endpoint==0))
            cases+=1
        # Actual marked-style raw SAT words; run() checks native inclusive timing.
        for F in (cnf([[1]]),cnf([[1,-1]]),cnf([[1]]*5)):
            assert V(F,"1") and run(code,F)==(False,"",k+1)
print(f"PI194 no-scan native endpoint and length-floor checks {cases}")
