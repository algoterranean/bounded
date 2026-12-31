import sys,itertools
sys.path.insert(0,'research/atg/continuation/C3329_C3336/A3329')
import full
K=full.Full()
tests=[([22,27],0,lambda w:True),([22,27,28,35],4,lambda w:True),([22,35],0,lambda w:w[0]==0),([28],0,lambda w:w[0]==0 and w[3]==1)]
total=0
for states,lane,guard in tests:
 n=0
 for s,a,w in itertools.product(states,range(4),itertools.product(range(3),repeat=5)):
  if not guard(w):continue
  _,acts=full.full_symbol(K.states[s],a,w)
  assert acts[lane]==w[lane] and acts[6+lane]==1,(s,a,w,acts)
  n+=1
 print(states,'lane',lane,'actual guarded row checks',n)
 total+=n
print('L3586 total',total)
