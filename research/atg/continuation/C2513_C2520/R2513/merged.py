"""Compose generic per-place weighted identities and receipt-only proof on actual chain CNFs.
Identity phase has no CNF premises. Import abstract composition by injective literal substitution.
Then prepend exact guarded CNF clauses and derive final empty by gate correctness.
"""
import json,sys,itertools
from collections import defaultdict
from ring_to_er import *
from er_charge import canon

def boolvec(A,l):return A.from_bits((l,)+tuple(A.E.false for _ in range(A.width-1)),[0,1],(l,))
def chain_bridges(comp,lengths):
 b=comp.b;E=comp.er;A=comp.A;cur=b.n;out=[];clause_vectors=[];cnf=[]
 for i,(offset,length,escape) in enumerate([(1,lengths[0],1),(2+lengths[0],lengths[1],-1)]):
  xs=[R(offset+j) for j in range(length+1)];lits=[x[1]+1 for x in xs];bg=lits[0];W=xs[0];pbool=[bg];cs=[(escape,bg)]
  for j in range(length):
   x,y=xs[j:j+2];pc=S(one,M(x,S(one,y)));p=E.Or(-lits[j],lits[j+1]);pbool.append(p);cs.append((escape,-lits[j],lits[j+1]))
   pv=boolvec(A,p);A.equiv(comp.expr(pc),pv,[comp.expr(x),comp.expr(y)])
   nw=R(cur);cur+=1;assert b.d[nw[1]]==M(W,pc);oldv=comp.expr(W);newg=E.And(bg,p)
   A.equiv(comp.expr(nw),boolvec(A,newg),[oldv,comp.expr(pc)]);W=nw;bg=newg
  vp=R(cur);cur+=1;assert b.d[vp[1]]==M(W,S(one,xs[-1]));q=-lits[-1];pbool.append(q);cs.append((escape,q))
  A.equiv(comp.expr(S(one,xs[-1])),boolvec(A,q),[comp.expr(xs[-1])]);old=comp.expr(W);bg=E.And(bg,q)
  A.equiv(comp.expr(vp),boolvec(A,bg),[old,comp.expr(xs[-1])]);out.append(bg);clause_vectors.append(pbool);cnf.extend(cs)
 return out,clause_vectors,cnf

def import_composition(E,path,subs):
 obj=json.load(open(path));mp={};litmp={i+1:x for i,x in enumerate(subs)};can=dict(litmp);oldn=obj['n_input'];assert len(set(map(abs,subs)))==len(subs) and not obj['cnf'];oldid=0
 def lit(x,m):return m[abs(x)] if x>0 else -m[abs(x)]
 for rec in obj['proof']:
  if rec[0]=='e':
   _,z,a,b=rec;assert z==oldn+1;oldn=z;ca,cb=lit(a,can),lit(b,can);canonical=E.And(ca,cb);aa,bb=lit(a,litmp),lit(b,litmp)
   E.n+=1;new=E.n;litmp[z]=new;can[z]=canonical;E.rec.append(['e',new,aa,bb]);E.stats['extensions']+=1
   for cl in [(-new,aa),(-new,bb),(new,-aa,-bb)]:mp[oldid]=E.add(cl);oldid+=1
   E.rup((-new,canonical));E.rup((new,-canonical))
  elif rec[0]=='r':
   _,c,h=rec;c=canon(lit(x,litmp) for x in c);E.rec.append(['r',list(c),[mp[j] for j in h]]);E.stats['rup']+=1;E.stats['hints']+=len(h);mp[oldid]=E.add(c);oldid+=1
  elif rec[0]=='t':
   c=canon(lit(x,litmp) for x in rec[1]);E.rec.append(['t',list(c)]);E.stats['tautologies']+=1;mp[oldid]=E.add(c);oldid+=1
  else:raise AssertionError(rec)
 return ([lit(x,litmp) for x in obj['receipt_zero_lits']], [lit(x,can) for x in obj['receipt_zero_lits']],lit(obj['residual_lit'],litmp),lit(obj['residual_lit'],can),[tuple(lit(x,can) for x in bits) for bits in obj['scalar_bits']],mp[obj['terminal']])

def force_rup(E,c,hints):
 c=canon(c);E.rec.append(['r',list(c),hints]);E.stats['rup']+=1;E.stats['hints']+=len(hints);return E.add(c)

def prepend_input(E,cnf):
 F=ER.__new__(ER);F.n=E.input_n;F.input_n=E.input_n;F.cnf=[canon(c) for c in cnf];F.db=[];F.occ=defaultdict(list);F.units=[];F.idx={};F.rec=[];F.gates={};F.stats=defaultdict(int)
 for c in F.cnf:F.add(c)
 shift=len(F.cnf)
 for r in E.rec:
  if r[0]=='e':
   _,z,a,b=r;assert z==F.n+1;F.n=z;F.rec.append(r);F.stats['extensions']+=1;F.add((-z,a));F.add((-z,b));F.add((z,-a,-b))
  elif r[0]=='t':F.rec.append(r);F.add(r[1]);F.stats['tautologies']+=1
  elif r[0]=='r':F.rec.append(['r',r[1],[i+shift for i in r[2]]]);F.add(r[1]);F.stats['rup']+=1;F.stats['hints']+=len(r[2])
 F.false=E.false;F.true=E.true;return F

def run(l1,l2,k,composition_path,path):
 lengths=(l1,l2);b2,t2,_,_,_=weight_proof(*lengths,2,k);b3,t3,_,_,_=weight_proof(*lengths,3,k)
 E=ER([],b2.n);c2=Compiler(b2,E);c3=Compiler(b3,E)
 rows,clauses,cnf=chain_bridges(c2,lengths);rows3,_,_=chain_bridges(c3,lengths);assert rows==rows3
 scalar2,used2=c2.compile(t2);scalar3,used3=c3.compile(t3)
 actualflags=[scalar2.flags[0],scalar3.flags[0]];actualunits=[E.rup((x,)) for x in actualflags]
 iz,cz,ir,cr,cbits,cond=import_composition(E,composition_path,[1,*rows]);print('imported independently checked abstract composition',len(E.rec),flush=True)
 # Connect imported abstract scalar gate bits to actual weighted ring receipt bits.
 units=[]
 for i,(comp,actual) in enumerate(((c2,scalar2),(c3,scalar3))):
  A=comp.A;bases=[comp.vals[0],boolvec(A,rows[0]),boolvec(A,rows[1])]
  for x,y in zip(actual.bits,cbits[i]):
   A.split((-x,y),bases);A.split((x,-y),bases)
  if actualflags[i]==cz[i]:czunit=actualunits[i]
  else:
   bridge=E.rup((-actualflags[i],cz[i]));czunit=force_rup(E,(cz[i],),[actualunits[i],bridge])
  link=E.rup((-cz[i],iz[i]));units.append(force_rup(E,(iz[i],),[czunit,link]))
 # Force exact receipt-only composition: the final conditional unit proof must
 # cite both imported scalar units and the imported abstract composition theorem.
 forced=force_rup(E,(-ir,),units+[cond]);link=E.rup((ir,-cr));terminal=force_rup(E,(-cr,),[forced,link])
 base_size=writeproof(E,path+'.identity.json',terminal,(-cr,),{'lengths':lengths,'k':k,'phase':'no input CNF','used_source':[used2,used3],'forced_composition':{'clause':forced,'hints':units+[cond],'terminal_scalar_units':actualunits}})
 # The original CNF clauses are now prepended, preserving identity hints.
 F=prepend_input(E,cnf)
 for i,(g,brow,cs) in enumerate(zip((1,-1),rows,clauses)):
  for c in cs:F.rup((g,c))
  F.rup((g,brow));F.rup((g,cr))
 F.rup((cr,));end=F.rup(())
 total=writeproof(F,path,end,(),{'lengths':lengths,'k':k,'phase':'actual guarded chain CNF refutation','identity_only_bytes':base_size,'identity_records':len(E.rec)})
 print('MERGED',lengths,k,'input clauses',len(cnf),'identity records',len(E.rec),'final records',len(F.rec),'bytes',total,'stats',dict(F.stats),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],sys.argv[5])
