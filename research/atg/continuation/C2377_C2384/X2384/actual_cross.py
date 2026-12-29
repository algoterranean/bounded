from pathlib import Path
from itertools import product
import sys,runpy
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'C2009_C2016/G2012'))
import outer as Q
R=runpy.run_path(str(here.parent/'ROOT2383/control.py'))
count=0
for f in R['forms']:
    raw=R['encode'](f); F=bytearray(map(int,raw));mat=R['direct_matrix'](raw)
    N=mat[0];m=R['max_id'](mat)
    for a in product((False,True),repeat=m):
        actual=Q.val(F,Q.mark(a))
        assert bool(actual)==R['eval_old'](raw,a)==R['eval_matrix'](mat,a+(False,)*(N-m))
        count+=1
print('actual pinned Q.val independent comparison',count)
