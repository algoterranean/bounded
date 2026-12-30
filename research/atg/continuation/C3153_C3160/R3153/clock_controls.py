from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2];sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
from poly_family import Family
N=Q.N;raw=tuple(N.encode_formula([[]]));assert len(raw)==6
for h in range(1,6):
 F=Family(N,h);F.choose((0,)*h)
 sign,t,_=F.run(raw);assert not sign and t>=2**F.M
 print('actual empty clause h',h,'M',F.M,'states',F.q,'elapsed',t,'enumerated assignments',2**F.M,'necessary d at least',(F.M+2)//3)
