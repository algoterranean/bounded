"""Standard evaluation reference for a first real W(c,2) exclusion.

This is NOT an all-stage model, not a formal PV derivation, and not the
symbolic SAT solver. It supplies a concrete standard consistency witness
for a genuine *selected* finite stage if that stage contains this exclusion.
"""
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'baseline'/'Track_A'))
import checks as native
def mark(w):return (1<<len(w))+sum((b=='1')<<i for i,b in enumerate(w))
def unmark(x):
 assert x>0
 return ''.join(str((x>>i)&1) for i in range(x.bit_length()-1))
e=native.table(1,lambda s,i,a,b:(1,a,b,1,1,1,0))
F='';a='';y=native.pair(F,a)
c=mark(e);t=mark(y)
assert t==2 and unmark(c)==e and unmark(t)==y
assert native.read_table(e) is not None
assert native.V(F,a) and native.run(e,F)==(True,'',1)
assert not native.W(e,y)
print('Actual original marked reference:',len(e),'raw bits; c.bit_length=',c.bit_length(),'; t=',t,'; Valid=1 G=1 W=0; inclusive Q=4, terminal step1 with verifying empty output')
if '--json' in sys.argv:
 print(json.dumps(dict(c=str(c),raw=e,t=t,F=F,answer=a,valid=True,good=True,W=False,Q=4,terminal=1),sort_keys=True))
