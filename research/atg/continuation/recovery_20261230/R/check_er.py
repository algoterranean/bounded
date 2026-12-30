"""Reconstructed independent R2505 verifier and RUP-to-literal-ER expander."""
import sys,json

def cset(c):
 assert isinstance(c,list) and all(type(x)==int and x!=0 for x in c)
 assert len(set(c))==len(c)
 return frozenset(c)
def ordered(c):return sorted(c,key=lambda x:(abs(x),x))
def check(path,expanded_path=None):
 p=json.load(open(path));n=p['n_input'];assert type(n)==int and n>=1
 orig=[cset(c) for c in p['cnf']];assert all(abs(x)<=n for c in orig for x in c)
 db=orig.copy();ext=orig.copy();mp=list(range(len(orig)));records=[]
 resolution=weakening=extensions=rup=taut=0
 def add_exp(c,r):
  records.append(r);ext.append(c);return len(ext)-1
 def valid_clause(c):return all(abs(x)<=n for x in c)
 for rec in p['proof']:
  kind=rec[0]
  if kind=='e':
   _,z,a,b=rec;assert all(type(x)==int and x!=0 for x in (z,a,b));assert z==n+1 and abs(a)<=n and abs(b)<=n;n=z
   clauses=[frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))]
   records.append(rec);extensions+=1
   for c in clauses:db.append(c);ext.append(c);mp.append(len(ext)-1)
  elif kind=='t':
   c=cset(rec[1]);assert valid_clause(c) and any(-x in c for x in c)
   db.append(c);mp.append(add_exp(c,rec));taut+=1
  elif kind=='r':
   c=cset(rec[1]);assert valid_clause(c) and not any(-x in c for x in c)
   hints=rec[2];assert hints
   assignment={abs(x):x<0 for x in c};forced=[]
   def status(x):return None if abs(x) not in assignment else assignment[abs(x)]==(x>0)
   for j,h in enumerate(hints):
    assert type(h)==int and 0<=h<len(db)
    clause=db[h];assert not any(status(x) is True for x in clause)
    unknown=[x for x in clause if status(x) is None]
    if j==len(hints)-1:
     assert not unknown;ci=mp[h];cur=ext[ci]
    else:
     assert len(unknown)==1;lit=unknown[0];assignment[abs(lit)]=lit>0;forced.append((lit,mp[h]))
   for lit,reason in reversed(forced):
    if -lit in cur:
      rc=ext[reason];assert lit in rc
      new=(cur-{-lit})|(rc-{lit});assert not any(-x in new for x in new)
      ci=add_exp(new,['s',ci,reason,-lit,ordered(new)]);cur=new;resolution+=1
   assert cur<=c
   if cur!=c:ci=add_exp(c,['w',ci,ordered(c)]);weakening+=1
   db.append(c);mp.append(ci);rup+=1
  else:raise AssertionError(kind)
 terminal=p.get('terminal',len(db)-1);target=frozenset(p.get('target',[]));assert 0<=terminal<len(db) and db[terminal]==target;assert ext[mp[terminal]]==target
 print('VERIFIED RUP',path,'records',len(p['proof']),'extensions',extensions,'rup',rup,'taut',taut,'explicit binary resolutions',resolution,'weakenings',weakening,flush=True)
 if expanded_path:
  q={'format':'ER-binary-resolution-v1','n_input':p['n_input'],'cnf':p['cnf'],'proof':records,'terminal':mp[terminal],'target':ordered(target)}
  open(expanded_path,'w').write(json.dumps(q,separators=(',',':')));check_exp(expanded_path)

def check_exp(path):
 p=json.load(open(path));n=p['n_input'];db=[cset(c) for c in p['cnf']];assert all(abs(x)<=n for c in db for x in c)
 for r in p['proof']:
  if r[0]=='e':
   _,z,a,b=r;assert z==n+1 and 0<abs(a)<=n and 0<abs(b)<=n;n=z
   db.extend([frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))])
  elif r[0]=='t':
   c=cset(r[1]);assert any(-x in c for x in c) and all(abs(x)<=n for x in c);db.append(c)
  elif r[0]=='s':
   _,i,j,pivot,cl=r;assert 0<=i<len(db) and 0<=j<len(db);assert pivot in db[i] and -pivot in db[j]
   c=cset(cl);assert c==(db[i]-{pivot})|(db[j]-{-pivot});db.append(c)
  elif r[0]=='w':
   _,i,cl=r;assert 0<=i<len(db);c=cset(cl);assert db[i]<=c and all(abs(x)<=n for x in c);db.append(c)
  else:raise AssertionError(r)
 assert db[p['terminal']]==frozenset(p.get('target',[]));print('VERIFIED EXPANDED',path,'records',len(p['proof']),'clauses',len(db),flush=True)
if __name__=='__main__':
 if sys.argv[1]=='--expanded':check_exp(sys.argv[2])
 else:check(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else None)
