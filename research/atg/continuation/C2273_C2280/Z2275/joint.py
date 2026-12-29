"""Actual conjunctive mixed-source-to-one-bank witnessed relative transport."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2265_C2272/Z2267'))
from bank import checked_bank,read_index,index_bits,U
import cartesian as T
from closure import Q,raw,mark,frames,width,andF
from holonomy import unary,word,integer

def payload(i,sources,slots,b):
 # Each source has separately paid d,c and ordered product rows.
 sf=b''.join(Q.frame(U(d)+U(c)+b''.join(word(b,r) for row in S for r in row)) for d,c,S in sources)
 ss=b''.join(Q.frame(U(q)+U(k)+word(b,delta)) for q,k,delta in slots)
 # Six fields distinguish this from the old exactly five-field bank leaf.
 return b''.join(Q.frame(x) for x in (index_bits(i),sf,ss,b'',b'',b''))

def rebuild_sources(b,w,sources,gates,out):
 fs=[T.actual_left(T.marked(T.builder(b,w,d,c,S,gates,out))) for d,c,S in sources]
 whole=fs[0];offs=[0]
 for F in fs[1:]:
  offs.append(width(whole))
  whole=andF(whole,F)
 return whole,tuple(fs),tuple(offs)

def checked_joint(B,p,N):
 try:
  if N<8 or len(p)>N*N:return None
  b,w,C,pools,gates,out,raws=B;f=frames(p)
  if len(f)!=6 or any(f[j] for j in (3,4,5)):return None
  i=read_index(f[0])
  if i>=len(raws):return None
  source_fields=frames(f[1]);ns=len(source_fields)
  if ns<2 or ns>N:return None
  sources=[];charge=0
  for dat in source_fields:
   d,j=T.readu(dat,0);c,j=T.readu(dat,j)
   if min(d,c)<1 or b*d>N or c*b*d>N or (len(dat)-j)%(b*d):return None
   L=(len(dat)-j)//(b*d)
   if L<1:return None
   charge+=T.primary_count(b,w,d,c,L)
   if charge>N:return None
   S=tuple(tuple(integer(dat[j+(r*d+k)*b:j+(r*d+k+1)*b]) for k in range(d)) for r in range(L))
   sources.append((d,c,S))
  slots=[];seen=set();cost=0
  for dat in frames(f[2]):
   q,j=T.readu(dat,0);k,j=T.readu(dat,j)
   if q>=ns or k>=sources[q][0] or len(dat)-j!=b:return None
   slot=q,k,integer(dat[j:])
   if slot in seen:return None
   seen.add(slot);cost+=sources[q][1]
   if cost>C:return None
   slots.append(slot)
  if not slots:return None
  lookup={};offsets=[];start=0
  for l,(q,k,delta) in enumerate(slots):
   d,c,S=sources[q];offsets.append(start);start+=c
   for j,s in enumerate(S):lookup.setdefault(s[k]^delta,(l,q,k,j))
  R=pools[i]
  if any(r not in lookup for r in R):return None
  F,fs,offs=rebuild_sources(b,w,sources,gates,out)
  if len(F)>N:return None
  target=T.builder(b,w,1,C,tuple((r,) for r in R),gates,out)
  if T.marked(target)!=raws[i]:return None
  return F,(i,b,w,C,tuple(sources),slots,offsets,R,lookup,fs,offs,target,raws[i])
 except (ValueError,TypeError,IndexError,OverflowError,AssertionError):return None

def project_joint(F,layout,wt):
 try:
  i,b,w,C,sources,slots,offsets,R,lookup,fs,offs,target,A=layout
  if not Q.val(F,wt):return None
  x=raw.unmark(wt);pads=[];responses=[]
  for (d,c,S),G,off in zip(sources,fs,offs):
   child=mark(x[off:off+width(G)])
   if not Q.val(G,child):return None
   z=raw.unmark(child)[1:];B=d*b;W=d*w
   pads.append(tuple(tuple(z[u*B:(u+1)*B]) for u in range(c)))
   ans=[]
   for j in range(len(S)):
    p=c*B+j*(c+W);sel=z[p:p+c]
    if sum(sel)!=1:return None
    ans.append((sel.index(1),tuple(z[p+c:p+c+W])))
   responses.append(ans)
  out=[]
  for q,k,delta in slots:
   c=sources[q][1]
   for u in range(c):out.extend(a^((delta>>j)&1) for j,a in enumerate(pads[q][u][k*b:(k+1)*b]))
  out.extend([0]*((C-sum(sources[q][1] for q,k,delta in slots))*b))
  for r in R:
   l,q,k,j=lookup[r];u,p=responses[q][j];idx=offsets[l]+u
   out.extend(int(t==idx) for t in range(C));out.extend(p[k*w:(k+1)*w])
  wa=mark(target.assignment(tuple(out)))
  return (i,wa) if Q.val(A,wa) else None
 except (ValueError,TypeError,IndexError,OverflowError,AssertionError):return None

def joint_evidence(bank,i,sources,slots):
 B=checked_bank(bank)
 if B is None:raise ValueError('invalid bank')
 b,w,C,R,gates,out,A=B
 F,_,_=rebuild_sources(b,w,sources,gates,out)
 p=payload(i,sources,slots,b)
 return F,p if checked_joint(B,p,len(F)) is not None else None
