from pathlib import Path
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
s=importlib.util.spec_from_file_location('raw',p);raw=importlib.util.module_from_spec(s);sys.modules[s.name]=raw;s.loader.exec_module(raw)
rows=cases=hits=0
for q in (1,2,3):
 for n in (1,2,3):
  v=tuple(i%2 for i in range(n**(q+1))); F=raw.encode([((i,b),) for i,b in enumerate(v)])
  good=raw.mark(v); bad=raw.mark((1-v[0],)+v[1:])
  assert raw.verify(F,good) and not raw.verify(F,bad)
  for b in (2,4,8,16,32):
   for mode in range(3):
    G=[(i*i+mode*i+1)%(b*b) if mode else 0 for i in range(b)]
    pre={w:i for i,w in enumerate(G)}
    fail=0
    for w in range(b*b):
     g=pre.get(w,0); h=bad if w in pre else good
     ok=raw.verify(F,h)
     assert 0<=g<b and (G[g]==w or ok)
     fail+=not ok; rows+=1
    assert fail==len(set(G)) and fail<=b and 2*(b*b-fail)>=b*b
    choices=list(range(b+1))
    assert any(raw.verify(F,bad if w in pre else good) for w in choices)
    hits+=1; cases+=1
print(f"native finite witness disjunctions={rows} image/probability cases={cases} hitting controls={hits}; easy calibration only")
