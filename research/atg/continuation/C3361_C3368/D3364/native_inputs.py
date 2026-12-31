from pathlib import Path
import sys,random
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'C3345_C3352/D3348'))
from indexed_kernel import *
rng=random.Random(3364);q=3
# actual old source with all action possibilities and terminal destinations
E=N.serialize([N.Row(r%(q+2),tuple((r+2*j)%3 for j in range(11)))for r in range(972*q)],q,5)
K=IndexedKernel(E);n=old_count(q);rad=[0,1,1,15,121,243,0,121,243,1815,121,121,121,242,5,75,5,5,5,5,5,150,75,5,5,5,1]
def kind(z):return 0 if z<q else 1 if z==q else 2
def dest(d):return core_count(q)+SIGNS.index(d)if d in SIGNS else encode_core(q,d)
xs=[];ys=[];off=0
for phase,(_,size)in enumerate(names(q)):
    r=rad[phase]
    for side in range(3):
      for _ in range(3):
        local=rng.randrange(size);p,slot=divmod(local,r)if r else (0,local)
        z=K.decode_core(side*n+off+local)
        for w,v in ((0,0),(1,1),(2,2),(rng.randrange(3),rng.randrange(3))):
          d,act=K.step(z,0,w,v);value=zz=0
          if phase in (18,19,20,26):
            row=K.rows[p];zz=row.dest
            j=slot if phase in (18,19)else 6+slot if phase==20 else 5
            value=row.actions[j]
          xs.append((q,p,zz,side,phase,slot,w,v,value,kind(zz),[dest(d),*act]))
    off+=size
for i in range(3*n,core_count(q)):
    z=K.decode_core(i)
    for w,v in ((0,0),(1,1),(2,2)):
      d,act=K.step(z,0,w,v)
      if z[0]=='arrive':_,mv,dst=z;p=q+SIGNS.index(dst)if dst in SIGNS else dst[1];phase=3;side=mv//2;sign=0
      elif z[0]=='qrew':phase=2;side=0;sign=SIGNS.index(z[1]);p=0
      else:phase=0 if z[0]=='clear_find'else 1;side=SIDES.index(z[1]);sign=SIGNS.index(z[2]);p=0
      ys.append((q,p,phase,side,sign,w,v,kind(p),[dest(d),*act]))
# Keep a compact but complete phase/side fixture set, exact generated output expressions.
def line(f,t):return f+' '+' '.join(map(str,t[:-1]))+' '+str(t[-1])
f=P/'NativeFixtures3364.lean'
f.write_text('import NativeControl3364\nopen ATG.PAResearch.D3364\n'+
    'def oldChecks3364 : List Bool := [\n'+',\n'.join(line('checkOld3364',t)for t in xs)+']\n'+
    'def outerChecks3364 : List Bool := [\n'+',\n'.join(line('checkOuter3364',t)for t in ys)+']\n'+
    '#eval (oldChecks3364.length,oldChecks3364.count false,outerChecks3364.length,outerChecks3364.count false)\n')
print('native actual ordinal row fixtures',len(xs),len(ys))
