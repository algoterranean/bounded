"""Direct standard arithmetic check on authenticated selected L596 instances.
This is auxiliary evidence for the literal *finite* stage, not the PV proof
of the instances and not a complete ground-bad-type standard model.
"""
import json,sys,operator
from pathlib import Path
import root602_standard_reference as ref

def evaluate(t):
 if set(t)=={'const'}:
  return {'0':0,'c':ref.c}[t['const']]
 f=t['fun'];args=tuple(map(evaluate,t['args']))
 funcs={'S':lambda x:x+1,'add':operator.add,'mul':operator.mul,
        'msp':lambda x,y:0 if y>=x.bit_length() else x>>y,
        'len':int.bit_length,'smash':lambda x,y:1<<(x.bit_length()*y.bit_length())}
 return funcs[f](*args)
def formula(f):
 op=next(iter(f))
 if 'eq' in f:return evaluate(f['eq'][0])==evaluate(f['eq'][1])
 if 'rel' in f:
  assert f['rel']=='le'
  return evaluate(f['args'][0])<=evaluate(f['args'][1])
 if op=='bool':return f[op]
 if op=='not':return not formula(f[op])
 v=list(map(formula,f[op]))
 if op=='and':return all(v)
 if op=='or':return any(v)
 if op=='implies':return not v[0] or v[1]
 if op=='iff':return v[0]==v[1]
 raise ValueError(f)
records=json.loads((Path(__file__).parent/'arithmetic596.json').read_text())['records']
for r in records:assert formula(r['formula']),r['id']
print('Actual standard reference satisfies',len(records),'selected genuine arithmetic ground instances; no full bad-type valuation claimed')
