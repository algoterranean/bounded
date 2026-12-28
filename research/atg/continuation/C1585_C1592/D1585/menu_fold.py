"""Actual native three-class fixture, plus BFS eligibility self-fold logic.
The general recursive native compiler is inherited mathematical interface;
this literal DFA independently realizes the concrete fixture's verdicts."""
from pathlib import Path
import importlib.util,sys,itertools
P=Path(__file__).resolve().parents[2]/"C1529_C1536"/"A1534"/"controls.py"
sp=importlib.util.spec_from_file_location("menu_fixture",P)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
T=A.tag(0,A.encode((((0,0),(0,1)),)))
K=A.tag(2,A.encode(((),((0,0),(0,1)))))
bad=()
def source(i,prefix):
    if i==0:return T,bad
    if i==1:
        # Previous actual marked assignment carries selected semantic bit.
        if A.unmark(prefix[0][2])[1]==0:return K,bad
        # Raw query depends on same-code earlier physical clock.
        bit=prefix[0][1]%2
        return A.tag(1,A.encode((((0,0),(0,1)),((0,bit),(0,1-bit))))),bad
    return K,bad

def candidates(F):
    return tuple(A.mark(w) for w in itertools.product((0,1),repeat=2) if A.verify(F,A.mark(w)))
# Actual fixed code prefix classifier; every execution uses same physical table.
q,run=A.make_dfa((1,1,0))
class Fold:
    def __init__(self):
        self.calls=0;self.maxrank=0;self.native_runs=0;self.skipped=0;self.term_hits=0;self.widths=[]
    def solve(self,key,depth=0):
        self.calls+=1;self.maxrank=max(self.maxrank,depth)
        paths=[([], {})]
        for i in range(3):
            candidates_level=[]
            for rs,cache in paths:
                F,w=source(i,rs)
                if i==2:
                    candidates_level.append((F,w,rs,cache,()))
                    continue
                # Baseline YES always. Exact candidate menu before current record.
                if (F,w) in cache:menu=(cache[F,w][2],)
                else:menu=candidates(F)
                if not menu:self.skipped+=1;continue
                candidates_level.append((F,w,rs,cache,menu))
            matches=[(F,w) for F,w,*_ in candidates_level if F==key]
            if matches:
                if i==2:
                    self.term_hits+=1
                    return all(A.verify(F,w) for F,w in matches)
                return True
            if i==2:return True
            new=[]
            for F,w,rs,cache,menu in candidates_level:
                if (F,w) in cache:new.append((rs+[cache[F,w]],cache.copy()));continue
                sign=self.solve(F,depth+1)
                actual,t=run(F);self.native_runs+=1
                assert sign==actual and sign
                for witness in menu:
                    assert A.verify(F,witness)
                    r=(sign,t,witness);c=cache.copy();c[F,w]=r
                    new.append((rs+[r],c))
            paths=new
            if depth==0:self.widths.append(len(paths))
        return True
f=Fold()
assert f.solve(T) and run(T)[0]
# Actual earlier YES carrying bit1 chooses the supported second query.
_,t=run(T);U,_=source(1,[(True,t,A.mark((0,1)))])
assert f.solve(U) and run(U)[0]
assert not f.solve(K) and not run(K)[0]
# Branch zero encounters K earlier, is ineligible under baseline YES,
# but actual K now returns NO; excluding that branch is a deliberate
# restriction of the searched prefix family, not pretending it fails Q.
assert source(1,[(True,t,A.mark((0,0)))])[0]==K
assert not candidates(K) and not A.verify(K,bad)
print(dict(actual_fixture_state_count=q,recursive_invocations=f.calls,max_depth=f.maxrank,physical_replay_runs=f.native_runs,discarded_ineligible=f.skipped,terminal_guard_hits=f.term_hits,prefix_widths=f.widths))
# Lookahead obstruction: two earlier passes require assignment of X even
# though each local positive query is an easy tautology.
cases=0;solves=0
for table in itertools.product((0,1),repeat=4):
    # exact 2-variable CNF forbids all rows where table bit=0
    xs=list(itertools.product((0,1),repeat=2))
    X=A.encode(tuple(tuple((j,1-b) for j,b in enumerate(x)) for x,z in zip(xs,table) if not z)
               +(((0,0),(0,1)),((1,0),(1,1))))
    ok=False
    for x in xs:
        val=A.verify(X,A.mark(x))
        # on actual always-YES code second query is tau iff x verifies X.
        Y=A.encode((((0,0),(0,1)),) if val else ((),((0,0),(0,1))))
        passes=any(A.verify(Y,A.mark((a,))) for a in (0,1))
        assert passes==val
        ok|=passes;cases+=1
    assert ok==any(table);solves+=ok
print(dict(lookahead_raw_prefix_controls=cases,positive_tables=solves))
