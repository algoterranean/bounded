"""Small check of the information separation in cycle5.md. No native execution."""
import itertools
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'baseline/Track_A'))
import checks
if not __debug__:
    raise RuntimeError("Assertions required")

def row(i, v, a):
    # First index is the identifier in this toy two-key example.
    guard = (a+14)//15
    ans = str(i)+format(v,'02b')
    prefix = checks.cnf([[1 if i else -1]]*(1+guard))
    body = checks.cnf([[j if ans[j-1]=='1' else -j] for j in (2,3)])
    F = prefix + body
    assert len(F) == 3*3*(3+1)//2 + 12*3 + 15*guard
    assert [x for x in map(''.join,itertools.product('01', repeat=3))
            if checks.V(F,x)] == [ans]
    return F,ans

def check(a):
    menus = set()
    for u,v in itertools.product(range(4),repeat=2):
        x,y = row(0,u,a),row(1,v,a)
        start = next(i for i in range(0,len(x[0]),a)
                     if x[0][i:i+a]!=y[0][i:i+a])
        assert start+a <= 15*(1 + (a+14)//15)
        for i, pair in enumerate((x,y)):
            for value in range(4):
                assert pair[0][:start+a] == row(i,value,a)[0][:start+a]
        menus.add((x[1],y[1]))
    assert len(menus)==16
    return len(menus)

if __name__=='__main__':
    print(json.dumps({a:check(a) for a in [1,2,7,16,32,65]},indent=2))
