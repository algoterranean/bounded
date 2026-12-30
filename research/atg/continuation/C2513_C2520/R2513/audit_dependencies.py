"""Independent structural + dependency audit, complementing exact ER checker."""
import json,sys
I=json.load(open(sys.argv[1]));F=json.load(open(sys.argv[2]));C=json.load(open(sys.argv[3]));assert I['cnf']==[] and C['cnf']==[]
assert I['n_input']==F['n_input'];l1,l2=F['lengths'];expected=[]
for offset,l,g in [(1,l1,1),(2+l1,l2,-1)]:
 xs=[offset+j+1 for j in range(l+1)];expected.append({g,xs[0]})
 expected.extend({g,-a,b} for a,b in zip(xs,xs[1:]));expected.append({g,-xs[-1]})
assert list(map(set,F['cnf']))==expected
# Identity-only proof is exactly prepended with CNF clause offset.
shift=len(F['cnf'])
for a,b in zip(I['proof'],F['proof']):
 if a[0]=='r':assert b==['r',a[1],[j+shift for j in a[2]]]
 else:assert a==b
clauses=[];parents={}
for rec in I['proof']:
 if rec[0]=='e':
  _,z,a,b=rec;clauses.extend([{-z,a},{-z,b},{z,-a,-b}])
 else:
  i=len(clauses);clauses.append(set(rec[1]));parents[i]=rec[2] if rec[0]=='r' else []
meta=I['forced_composition'];f=meta['clause'];u,v,h=meta['hints'];assert parents[f]==[u,v,h] and len(clauses[u])==len(clauses[v])==1
zu,=clauses[u];zv,=clauses[v];assert -zu in clauses[h] and -zv in clauses[h] and clauses[h]-{-zu,-zv}==clauses[f]
# Both literal resolutions are needed in this exact chosen terminal line.
assert len(clauses[h]-{-zu})>len(clauses[f]) and len(clauses[h]-{-zv})>len(clauses[f])
seen=set();stack=[f]
while stack:
 i=stack.pop()
 if i not in seen:seen.add(i);stack.extend(parents.get(i,[]))
assert all(i in seen for i in meta['terminal_scalar_units'])
print('PASS actual CNF exact',len(expected),'clauses; no-input identity trace exact prefix',len(I['proof']),'records; both explicit receipt units resolved; both scalar terminals in dependency DAG',len(seen),'clause nodes')
# Independent free-row witness at either omitted prime and at insufficient precision.
k=C['k'];w=[18,12];m=[2**(2*k),3**(2*k)]
for i in (0,1):
 assert w[i]**k%m[i]!=0 and w[i]**k%m[1-i]==0
 assert w[i]**k%(2**k)==w[i]**k%(3**k)==0
 for j in range(k):assert w[i]**k*(2 if i==0 else 3)**j%m[i]!=0
print('PASS exact free-interface countermodels for omission of either place, lower precision and every lower power')
