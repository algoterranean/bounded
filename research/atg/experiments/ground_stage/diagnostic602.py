"""Actual selected conditional stage omits bit ranges; inspect symbolic SAT witness."""
from pathlib import Path
import json
from check602 import canon
p=Path(__file__).parent/'combined597_stage'
s=json.loads((p/'stage.json').read_text())
a=json.loads((p/'root602_model.json').read_text())['values']
E={tuple(sorted(map(canon,v['terms']))):a[v['id']-1] for v in s['variables'] if v['kind']=='equality'}
zero={'const':'0'};one={'fun':'S','args':[zero]};c={'const':'c'}
for fn in ('FirstAppendHi598','FirstAppendLo598'):
 t={'fun':fn,'args':[c]}
 assert not E[tuple(sorted(map(canon,[t,zero])))]
 assert not E[tuple(sorted(map(canon,[t,one])))]
print('Conditional selected stage diagnostic: both first-append terms unequal to both 0 and 1 in checked symbolic model; omitted genuine Boolean range constraints must be restored')
