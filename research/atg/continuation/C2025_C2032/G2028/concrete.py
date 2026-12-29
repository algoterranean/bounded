"""Convert actual G2020 receipts to literal object-natural-deduction
constructor proofs, keeping each prior line as a hypothesis, then cut
the entire sequential chain. Output Lean uses actual BinaryPVProof
import through ObjectPullback. The isolated replay uses verbatim syntax."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import *
def ls(c):return '['+','.join(f'({abs(x)},{str(x>0).lower()})' for x in sorted(c))+']'
def arr(cs):return '['+','.join(map(ls,cs))+']'
# Actual physical emitted image matched and both receipts verified before
# conversion; repeated opposite-sign, duplicate old literals and unused gaps.
C=(((2,1),(2,0),(2,1)),((0,0),))
F=N.encode_formula(C)
p,pq,pr=S.compile_source(('start',),S.sparse_step)
parsed=N.parse(p,2);assert parsed==(pq,tuple(pr))
M=N.Machine(F,2,pq,lambda s,a,w:pr[N.scan_index(s,a,w)])
M.run(600*(len(F)+2)**2);assert M.s==pq;K=tuple(M.out)
out=['import ObjectPullback','namespace ATG.G2028','open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000']
stats=[]
for name,fun,rev in [('FW',forward,False),('BW',backward,True)]:
 P,goals=fun(C);assert actual_receipt(F,K,P,goals,rev)
 B=P.base+P.defs
 out += [f'def {name}Base : List (List Lit) := {arr(B)}',
         f'def {name}Lines : List (List Lit) := {arr(P.lines)}',
         f'def {name}Ctx (i : Nat) : List (List Lit) := ({name}Lines.take i).reverse ++ {name}Base']
 for i,(line,rule) in enumerate(zip(P.lines,P.data)):
  ctx=f'({name}Ctx {i})'
  out.append(f'theorem {name}Step{i} {{n : Nat}} (a : Nat→Form n) : Derives ({ctx}.map (clauseForm a)) (clauseForm a ({ls(line)} : List Lit)) := by')
  def hyp(k):return f'(clause_hyp a {ctx} {k} (by decide))'
  if rule[0]=='input' or rule[0]=='def':
   j=rule[1]+(0 if rule[0]=='input' else len(P.base))
   out.append('  exact '+hyp(i+j))
  elif rule[0]=='weak':
   j=rule[1];out.append(f'  exact weakening_object a {ls(P.lines[j])} {ls(line)} (dec_sub _ _ (by decide)) {hyp(i-1-j)}')
  elif rule[0]=='res':
   _,j,k,v=rule
   a,b=ls(P.lines[j]),ls(P.lines[k]);pivot=abs(v);sign=str(v>0).lower()
   out.append(f'  have h := resolution_object a {a} {b} {pivot} {sign} {hyp(i-1-j)} {hyp(i-1-k)}')
   out.append(f'  exact weakening_object a (resolved {a} {b} {pivot} {sign}) {ls(line)} (dec_sub _ _ (by decide)) h')
  else:raise AssertionError(rule)
 out.append(f'theorem {name}Chain {{n : Nat}} (a : Nat→Form n) : ProofChain ({name}Base.map (clauseForm a)) ({name}Lines.map (clauseForm a)) := by')
 # one proof chain constructor per real line. No prior proof tree expansion.
 chain='.nil'
 for i in reversed(range(len(P.lines))):chain=f'.cons ({name}Step{i} a) ({chain})'
 out.append('  exact '+chain)
 for j,i in enumerate(goals):
  out.append(f'theorem {name}Goal{j} {{n : Nat}} (a : Nat→Form n) : Derives ({name}Base.map (clauseForm a)) (clauseForm a {ls(P.lines[i])}) := by')
  out.append(f'  apply chain_discharge ({name}Chain a)')
  out.append(f'  exact clause_hyp a ({name}Ctx {len(P.lines)}) {len(P.lines)-1-i} (by decide)')
 # all explicitly named steps checked; final goals and chains axiom prints
 for i in range(len(P.lines)):out.append(f'#print axioms {name}Step{i}')
 out.append(f'#print axioms {name}Chain')
 for j in range(len(goals)):out.append(f'#print axioms {name}Goal{j}')
 stats.append((name,len(P.lines),len(goals)))
out.append('end ATG.G2028')
Path(__file__).with_name('Concrete.lean').write_text('\n'.join(out)+'\n')
print('actual physical source bits',len(p),'old raw',len(F),'new raw',len(K),'elapsed',M.t,'literal object receipt lines/goals',stats)
