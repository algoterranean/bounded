import LiveScan2724
import BinaryPVFOL
import Mathlib.Tactic.FinCases
namespace ATG.G2724.Syntax
open ATG.G2724 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVIteration ATG.BinaryPVBaseAxioms
noncomputable section

/-- Literal formed LPV next challenge term of four numeric arguments
(g paid clock, c teacher code, w field width, K block size). -/
def kptMove : Term 4 := .app liveCode .var

theorem actual_kpt_value (g c w K:Nat):value standardStructure kptMove ![g,c,w,K]=tableState g c w K g.size:=by
  rw [standard_value]
  change evalCode liveCode ![g,c,w,K]=_
  exact live_exact _ _ _ _

/-- Literal object-language open query with five arguments. No extra
function symbol, oracle or unbounded quantifier inserted in the source. -/
def scanQuery : Form 5 := .eq (.app scanLoop .var) one

theorem actual_query (g c w K x:Nat):Holds standardStructure (push g ![c,w,K,x]) scanQuery ↔
    (∃ i : Nat, (i < g.size) ∧ (x * K ≤ i) ∧ (i < (x+1) * K) ∧ (tag c w i = 1)) := by
  change evalCode scanLoop (push g ![c,w,K,x])=1 ↔ _
  exact scan_iff _ _ _ _ _

-- No additional witness-width parameter is required in the actual historical
-- n,c source interface: K=N=|n|, G=N^2, w=|N+G|.
def gates2 : Term 2 := .app clockMul ![.var 0,.var 0]
def width2 : Term 2 := len (add (len (.var 0)) (len gates2))
def paidMove : Code 2 := .compose (.app liveCode ![gates2,.var 1,width2,len (.var 0)])

theorem paid_exact (n c:Nat):
    evalCode paidMove ![n,c]=evalCode liveCode ![evalCode clockMul ![n,n],c,(n.size+n.size*n.size).size,n.size] := by
  change evalCode liveCode (fun i=>evalTerm (![gates2,.var 1,width2,len (.var 0)] i) ![n,c])=_
  have hg:evalTerm gates2 ![n,c]=evalCode clockMul ![n,n]:=rfl
  have hw:evalTerm width2 ![n,c]=(n.size+n.size*n.size).size:=by
    change (n.size+(evalTerm gates2 ![n,c]).size).size=_
    rw [hg,clockMul_exact]
  congr 1
  funext i;fin_cases i <;> first | exact hg | exact hw | rfl

theorem paid_read (n c x:Nat)(hx:x<n.size*n.size):
    evalCode paidMove ![n,c]/2^(n.size*n.size-1-x)%2=1 ↔
      (∃ i : Nat, (i < n.size*n.size) ∧ (x * n.size ≤ i) ∧
         (i < (x+1) * n.size) ∧ (tag c (n.size+n.size*n.size).size i = 1)) := by
  rw [paid_exact]
  let g:=evalCode clockMul ![n,n]
  have hg:g.size=n.size*n.size:=clockMul_exact _ _
  have h:=actual_read g c (n.size+n.size*n.size).size n.size x (by omega)
  rw [hg] at h
  exact h

#print axioms paid_exact
#print axioms paid_read
#print axioms actual_kpt_value
#print axioms actual_query
end
end ATG.G2724.Syntax
