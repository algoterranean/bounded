from itertools import product
checks=0
for k in (1,2):
 m=1<<k
 for actual in product((0,1),repeat=m):
  bits=tuple(int(any(actual[j] and (j>>l&1) for j in range(m))) for l in range(k))
  for b in product((0,1),repeat=k):
   if b==bits:continue
   j=sum(x<<l for l,x in enumerate(b))
   assert any(actual)==any(x for i,x in enumerate(actual) if i!=j)
   checks+=1
print('masked-OR deletion truth controls',checks)
# actual semantic restriction truth table on every function on up to 3 variables;
# explore every permitted deletion choice with fixed first-group ordering (k=1 or 2).
checks=0;states=0
for v in range(1,4):
 for vals in product((0,1),repeat=(1<<v)):
  for k in (1,2):
   B=1<<k
   def sat(pref):
    d=len(pref);a=sum(x<<(d-i-1) for i,x in enumerate(pref));
    return any(vals[a*(1<<(v-d)):(a+1)*(1<<(v-d))])
   frontier={()}
   frontiers={tuple(frontier)}
   for d in range(v):
    todo=[tuple(p+(b,) for p in fs for b in (0,1)) for fs in frontiers];done=set();seen=set()
    while todo:
     fs=todo.pop()
     if fs in seen:continue
     seen.add(fs);states+=1
     if len(fs)<B:done.add(fs);continue
     truth=[sat(p) for p in fs[:B]]
     b=tuple(int(any(truth[j] and (j>>l&1) for j in range(B))) for l in range(k))
     for bad in product((0,1),repeat=k):
      if bad==b:continue
      j=sum(x<<l for l,x in enumerate(bad));out=fs[:j]+fs[j+1:]
      assert any(map(sat,fs))==any(map(sat,out)), (v,vals,k,fs,truth,b,bad,j,out);todo.append(out)
    frontiers=done
   for fs in frontiers:assert any(map(sat,fs))==any(vals);checks+=1
print('all Boolean restriction pruning terminal controls',checks,'intermediate states',states)
# witness-state transfer: if removed is active, certified OR-preservation offers a surviving true member.
checks=0
for vals in product((0,1),repeat=4):
 for j in range(4):
  if vals[j] and sum(vals)==1:continue
  for active in range(4):
   if not vals[active]:continue
   new=active if active!=j else next(i for i,a in enumerate(vals) if a and i!=j)
   assert new!=j and vals[new];checks+=1
print('witness-state deletion transfer controls',checks)
