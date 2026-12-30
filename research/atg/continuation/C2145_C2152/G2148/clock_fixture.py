"""ROOT2151 two-paid-clock formula on actual measured tiny wrapper fixture.
Factorizes old Q trace already accepted in wrapper_control and actual
historical clock recurrence here; avoids rerunning large code parser."""
from canonical import N
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1993_C2000/D1994'))
from virtual_wrapper import build_target
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
E,q,rows=build_target(1)
# Actual empty legal host / key fixture measured in wrapper_control:
# standalone canonical elapsed23, target elapsed2, wrapper elapsed227.
n=m=0;P=23;T=2;S=227;j=5;d=1;L=len(E);C=1;B=max(P,T,S,1)
def pc(a,k,b):
 v=1
 for _ in range(k):v=min(b,a*v)
 return v
assert Q.check_clock(n,P,j,Q.pack_clock(n,P,j))
assert Q.check_clock(m,T,d,Q.pack_clock(m,T,d))
assert S<=min(B,C*pc(P+T+n+L,C,B))
dp=C*(j+d+L+3)
new=Q.pack_clock(n,S,dp)
assert Q.check_clock(n,S,dp,new)
assert len(new)==(dp+1)*(S+1)+1
print('measured two-stage ROOT2151 paid clock','P/T/S',P,T,S,'j/d/L/C',j,d,L,C,'new degree',dp,'clock bits',len(new),'accepts historical check_clock')
