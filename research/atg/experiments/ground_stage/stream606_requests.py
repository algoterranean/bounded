#!/usr/bin/env python3
"""Selected literal Def2.2 instances from formed native streaming library.
No W equivalence theorem or new type assumption approved by these records.
"""
from pathlib import Path
import json
from formation604 import ground,const,fn
HERE=Path(__file__).resolve().parent
lib=json.loads((HERE/'stream606_library.json').read_text());c=const('c');t=fn('T598',c);two=fn('S',fn('S',const('0')))
req=[]
def add(name,kind,sub):req.append({'id':'R606.'+name+'.'+kind,'schema_id':'J06.formation.'+name+'.'+kind,'substitution':sub})
for n in ['Qprefix598','FirstAppendHi598','FirstAppendLo598','T598','ValidShort606']:add(n,'def',{'x':c})
for n in ['Wshort606','Final606','Init606','PairShape606','Q606']:
    add(n,'def',({'p':t} if n=='PairShape606' else {'e':c} if n=='Q606' else {'e':c,'p':t}))
add('Stream606','base',{'e':c,'p':t});add('Stream606','bound',{'e':c,'p':t,'y':fn('SmallClock606',c,t)})
basis,manifest=ground(lib,req)
(HERE/'stream606_ground_requests.json').write_text(json.dumps(req,indent=2)+'\n');(HERE/'stream606_ground.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('R606 selected',len(req),'literal guarded formation instances; no unguarded or native equivalence theorem asserted')
