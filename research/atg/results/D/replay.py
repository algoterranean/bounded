"""Two explicit seeded codes, three queries, no selector assumed."""
import json
import sys
from pathlib import Path
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "baseline/Track_A"))
import checks as M
assert __debug__
X = M.cnf([[1]])
Y = M.cnf([[-1]])
assert M.V(X,"1") and M.V(Y,"0")
def make(q):
    # On every input accept and write 1 in the first step. Encode X in
    # unreachable rows, one state per seed bit. Vary q by one padding state.
    def row(s,i,a,b):
        return (q,a,b,1,1,1,2 if s==0 else 1+int((X+"0")[s-1]))
    return M.table(q,row)
codes = [make(q) for q in (1+len(X),2+len(X))]
assert len(set(codes))==2
answers = {}
log = []
# Query index 1 only after y0 is a verified failure. Repeat code 0.
for index in [0,1,0]:
    e = codes[index]
    y = M.pair(Y,"0")
    assert answers.setdefault(e,y)==y
    assert M.W(e,y) and not M.W(e,M.pair(X,"1")) and len(y)<=len(e)+2
    assert not M.W(e,"1") and not M.V(X,"0") and M.read_table(e)
    log.append(dict(index=index,m=len(e),window=len(e)+2,y=y,run=M.run(e,Y),
                    verified_failure=M.W(e,y),projected="0",valid_projection=M.V(X,"0")))
print(json.dumps(dict(k=1,X=X,trace=log,unique_queries=len(answers)),indent=2))
