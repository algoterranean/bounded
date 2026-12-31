"""Physical selected source destination and all six action reads."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N,I
O=Full()
reads=[588,708,827,944,1061,1178];lows=[629,748,866,983,1100,1182];ends=[1190,1191,228]
checked=0
for t,i,u,v in product(range(3),range(6),range(2),range(2)):
 if 2*u+v>2:continue
 a=2*u+v
 for ip,w in product(range(4),product(range(3),repeat=5)):
  if w[3]!=u:continue
  row=O.row(reads[i]+t,ip,w)
  assert row.dest==lows[i]+2*t+u and row.actions==w+(1,)+(1,1,1,2,1)
  ww=w[:3]+(v,)+w[4:];wr=list(ww);mv=[1,1,1,2,1];im=1
  if i<2:wr[i]=a
  elif i==2:im=a
  elif i in (3,4):mv[i-3]=a
  elif a:wr[2]=a-1;mv[2]=2
  row=O.row(lows[i]+2*t+u,ip,ww)
  assert row.dest==(reads[i+1]+t if i<5 else ends[t]) and row.actions==tuple(wr)+(im,)+tuple(mv)
  checked+=2
drows=0
for tag,u,v in [(0,0,1)]+[(t,1,0) for t in range(3)]:
 for ip,w in product(range(4),product(range(3),repeat=5)):
  if w[3]!=u:continue
  r=O.row(390+tag,ip,w)
  assert r.dest==467+2*tag+u and r.actions==w+(1,)+(1,1,1,2,1)
  ww=w[:3]+(v,)+w[4:];wr=list(ww);wr[4]=1 if u==0 else 0
  r=O.row(r.dest,ip,ww)
  assert r.dest==(390 if u==0 else 511+tag) and r.actions==tuple(wr)+(1,)+(1,1,1,2,2 if u==0 else 0)
  drows+=2
F=N.encode_formula([[(0,1)],[(1,0)]])
nz=lambda t:{j:v for j,v in t.items() if v}
cases=steps=destbits=actionbits=0
eraserows=eraseprefix=layoutbits=0
for t,a,w in product(range(3),range(4),product(range(3),repeat=5)):
 if w[4] not in (1,2):continue
 row=O.row(349+t,a,w);wr=list(w)
 if w[4]==1:wr[4]=0
 assert row.dest==(349+t if w[4]==1 else 390+t) and row.actions==tuple(wr)+(1,)+(1,1,1,1,0 if w[4]==1 else 2)
 eraserows+=1
def clamp(pos,mv,n=None):
 return max(0,pos-1) if mv==0 else pos if mv==1 else (pos+1 if n is None else min(n+1,pos+1))
for q,mode in product(range(1,5),range(3)):
 rows=[N.Row((s+a+sum(w)+mode)%(q+2),tuple((s+a+sum(w)+mode+i)%3 for i in range(6)))
       for s,a,w in product(range(q),range(4),product(range(3),repeat=2))]
 E=N.serialize(rows,q,2);code=I.expanded(E)
 heads=[1]
 for r in rows:heads.append(heads[-1]+16+(2*r.dest if r.dest<q else 0))
 for j,r in enumerate(rows):
  s=j//36;a=(j%36)//9;w0=(j%9)//3;w1=j%3
  tag0=0 if r.dest<q else 1 if r.dest==q else 2
  d0=r.dest if tag0==0 else 0
  raw0=q+1+j*(N.width(q)+12)+N.width(q)
  expected=tuple(N.bits(tag0,2))+(0,1)*d0+(1,0)+tuple(E[raw0:raw0+12])
  assert tuple(code[heads[j]:heads[j+1]])==expected
  layoutbits+=len(expected)
  # Choose a genuine actual source input position with corresponding scan.
  ips=[k for k in range(len(F)+2) if (0 if k==0 else 3 if k==len(F)+1 else 1+F[k-1])==a]
  if not ips:continue
  ip=ips[0];tag=0 if r.dest<q else 1 if r.dest==q else 2;d=r.dest if tag==0 else 0
  S=5; codepos=heads[j]
  T0={1:w0,2:2};T1={2:w1,3:1};T2={0:2,1:1};T3=dict(enumerate(code))|{len(code):2}
  T4={0:2,1:1,2:0,3:1,4:0,S:2,**{S+k:1 for k in range(1,s+1)},S+s+1:0}
  M=N.Machine(F,5,O.q,O.row);M.s=234;M.h=ip;M.head=[1,2,2,codepos,S+s+1];M.tapes=[dict(t) for t in (T0,T1,T2,T3,T4)]
  bound=2+(2*s+2)+(2*d+2+d+1)+12+8 # generous local guard
  while M.s!=ends[tag]:
   if M.s==349+tag:
    k=M.head[4]-S
    assert 0<=k<=s and M.head[3]==codepos+2 and M.h==ip
    assert nz(M.tapes[4])==nz({j:v for j,v in T4.items() if j<=S}|{S+i:1 for i in range(1,k+1)})
    assert all(nz(M.tapes[j])==nz(t0) for j,t0 in enumerate((T0,T1,T2,T3)))
    eraseprefix+=1
   M.step();assert M.t<=bound,(q,j,tag,M.s,M.t)
  w0a,w1a,im,m0,m1,oo=r.actions
  assert M.t==2+s+1+2*d+2+d+1+12
  assert M.h==clamp(ip,im,len(F))
  assert M.head==[clamp(1,m0),clamp(2,m1),2+(oo>0),heads[j+1],S]
  assert nz(M.tapes[0])==nz(T0|{1:w0a})
  assert nz(M.tapes[1])==nz(T1|{2:w1a})
  assert nz(M.tapes[2])==nz(T2|({2:oo-1} if oo else {}))
  assert nz(M.tapes[3])==nz(T3)
  assert nz(M.tapes[4])==nz({j:v for j,v in T4.items() if j<=S}|{S+k:1 for k in range(1,d+1)})
  cases+=1;steps+=M.t;destbits+=d;actionbits+=12
print('actual finite action rows',checked,'destination pair rows',drows,'complete selected row controls',cases,
      'actual destination strokes',destbits,'action bits',actionbits,'native physical transitions',steps)

print('actual old-state erase rows',eraserows,'old erase prefix checks',eraseprefix,'exact original row layout bits',layoutbits)
