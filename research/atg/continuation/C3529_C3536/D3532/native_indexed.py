import sys
from itertools import product
from array import array
import hashlib
sys.path.insert(0,'research/atg/continuation/C3521_C3528/D3524')
from controls import symbol,materialize,N
STATIC=('start','skip1','skip2','copy','rew0','restore4','mstart','mone','mtwo','measure','rewinput','rewbase')
ROUND=('round','divide','blockback','partialback','wipe','rewdest')
def qcut(h):assert h>=1;return 16+6*h
def decode(h,i):
 assert 0<=i<qcut(h)
 if i<12:return (STATIC[i],)
 if i<12+6*h:
  j,p=divmod(i-12,6);return ROUND[p],j
 r=i-(12+6*h)
 return [('final',h-1),('wipefinal',2 if h%2==1 else 0),('basewipe',),('baseback',)][r]
def encode(h,st):
 if st[0] in STATIC:
  assert len(st)==1;return STATIC.index(st[0])
 if st[0] in ROUND:
  j=st[1];assert 0<=j<h;return 12+6*j+ROUND.index(st[0])
 if st[0]=='final':
  assert st[1]==h-1;return 12+6*h
 if st[0]=='wipefinal':
  assert st[1]==(2 if h%2==1 else 0);return 13+6*h
 if st==('basewipe',):return 14+6*h
 if st==('baseback',):return 15+6*h
 raise ValueError(st)
def indexed(h,z,a,w):
 d,acts=symbol(decode(h,z),a,w,h)
 return N.Row(qcut(h)+(d==N.NO) if isinstance(d,str) else encode(h,d),acts)
def controls():
 scans=list(product(range(4),product(range(3),repeat=5)))
 checked=0
 for h in range(1,8):
  S,orig=materialize(h);q=qcut(h)
  assert q==len(S) and set(S)=={decode(h,z) for z in range(q)}
  b={st:i for i,st in enumerate(S)}
  rows=[indexed(h,z,a,w)for z in range(q)for a,w in scans]
  for z in range(q):
   st=decode(h,z);assert encode(h,st)==z
   for a,w in scans:
    r=rows[N.scan_index(z,a,w)];R=orig[N.scan_index(b[st],a,w)]
    assert r.actions==R.actions
    assert (r.dest==R.dest if r.dest>=q or R.dest>=q else decode(h,r.dest)==S[R.dest])
    checked+=1
  print('degree',h,'states',q,'literal indexed rows',len(rows))
  del orig,rows
 print('rectangular cut source conjugacy',checked)
sys.path.insert(0,'research/atg/continuation/C3329_C3336/A3329')
import full as FO
def integrated(h):
 O=FO.Full();qO=O.q;q=qO+qcut(h)
 init2=O.ids[('init2',)];fbefore=O.ids[('f_before',)];fb=O.ids[('fb',FO.B.START)]
 D=array('I');A=bytearray();scans=list(product(range(4),product(range(3),repeat=5)))
 hash=hashlib.sha256();hash.update(b'\1'*q+b'\0')
 width=N.width(q);dCache={};aCache={};redirect=0
 for z in range(q):
  for a,w in scans:
   if z<qO:
    r=O.row(z,a,w);d=r.dest
    if z==init2 or(z==fbefore and w[4]==2):
     assert d==fb;d=qO;redirect+=1
    elif d>=qO:d=q+(d==qO+1)
   else:
    r=indexed(h,z-qO,a,w)
    d=fb if r.dest==qcut(h) else q+1 if r.dest==qcut(h)+1 else qO+r.dest
   D.append(d);A.extend(r.actions)
   if d not in dCache:dCache[d]=bytes(N.bits(d,width))
   if r.actions not in aCache:aCache[r.actions]=bytes(b for u in r.actions for b in N.bits(u,2))
   hash.update(dCache[d]);hash.update(aCache[r.actions])
 hash.update(b'\1')
 assert redirect==972+324
 print('fixed O',qO,'init2',init2,'f_before',fbefore,'fb_START',fb,'redirect',redirect,flush=True)
 print('integrated degrees',h,'states',q,'rows',len(D),'bits',q+2+len(D)*(width+22),'SHA',hash.hexdigest(),flush=True)
 def row(z,a,w):
  i=N.scan_index(z,a,w);return N.Row(D[i],tuple(A[11*i:11*i+11]))
 return O,q,row,fb
if __name__=='__main__':
 controls()
 O,q,row,fb=integrated(1)
 cnt=0
 for n in range(5):
  F=tuple(i%2 for i in range(n));B=n+2
  for s in range(1,B+4):
   M=N.Machine(F,5,q,row)
   M.s=O.q;M.tapes[4]={0:2,**{i:1 for i in range(1,s+1)},s+1:2,s+2:1,s+4:2};M.head[4]=s+1
   while M.s<q and M.s!=fb and M.t<1000*(s+n+2):M.step()
   assert (M.s==fb)==(s<=B+1) and (M.s in (fb,q+1))
   cnt+=1
 for F in [(),(0,),(1,),N.encode_formula([[(0,0)]]),N.encode_formula([[(0,1)]])]:
  M=N.Machine(F,5,q,row)
  M.run(500000)
  assert M.s>=q,(F,M.s,M.t)
  print('blank-init integrated',len(F),'YES' if M.s==q else 'NO','elapsed',M.t,flush=True)
 print('integrated stage ready controls',cnt)
 F=N.encode_formula([[]]);M=N.Machine(F,5,q,row)
 entries=[]
 while M.s<q and M.t<1000000:
  if M.s==O.q: entries.append((M.t,M.head[4]-1))
  M.step()
 assert M.s==q+1 and entries[-1][1]==len(F)+4,(M.s,entries,M.t)
 print('blank-init legal negative cutoff',len(F),'NO','elapsed',M.t,'stage entries',entries)
