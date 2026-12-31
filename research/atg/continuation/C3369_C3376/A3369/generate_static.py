from pathlib import Path
from itertools import product
import sys
P=Path(__file__).resolve().parent
R=P.parents[1]
sys.path.insert(0,str(R/'C3345_C3352/A3345'))
from rect import STATIC,S,static_id,local,YES,NO
assert S==67
packed=[]
for z,a,w,v in product(STATIC,range(4),range(3),range(3)):
    if z==('call_start',):
        dest=S;acts=(w,v,1,1,1,0)
    else:
        d,acts=local(z,a,w,v)
        dest=68 if d==YES else 69 if d==NO else static_id(d)
    assert dest is not None and 0<=dest<=69 and len(acts)==6 and all(0<=x<3 for x in acts)
    t=dest
    for x in acts:t=3*t+x
    assert t//729==dest and tuple((t//3**(5-j))%3 for j in range(6))==acts
    packed.append(t)
assert len(packed)==2412
rows=[', '.join(map(str,packed[i:i+24]))for i in range(0,len(packed),24)]
source='import Std\nnamespace ATG.PAResearch.A3369\ndef staticPackedData3369 : Array Nat := #[\n'+',\n'.join(rows)+'\n]\nend ATG.PAResearch.A3369\n'
(P/'StaticData3369.lean').write_text(source)
print('actual fixed wrapper slots',S,'physical rows',len(packed),'packed literal row fields exact',len(packed)*7)
print('round/flipStart',static_id(('round',)),static_id(('flipStart',)))
