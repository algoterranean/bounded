import sys,itertools
sys.path.insert(0,'research/atg/continuation/C3329_C3336/A3329')
import full
K=full.Full()
for states,tapes in [([22,27,28,35],[0,4]),([14,16,18],[0,3,4]),([8,10,12],[0,2,3])]:
 n=bad=0;patterns=set()
 for s,a,w in itertools.product(states,range(4),itertools.product(range(3),repeat=5)):
  _,acts=full.full_symbol(K.states[s],a,w)
  n+=1
  if not all(acts[j]==w[j] and acts[6+j]==1 for j in tapes):
   bad+=1;patterns.add((s,w[3],acts[0],acts[6]))
 print('states',states,'rows',n,'bad',bad,'patterns',sorted(patterns))
