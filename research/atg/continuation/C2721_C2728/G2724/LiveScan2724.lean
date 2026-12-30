import BinaryPVIteration
import Mathlib.Tactic.FinCases
import BinaryPVCompare
namespace ATG.G2724
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVGrammarBits
noncomputable section
set_option maxHeartbeats 3000000

def twoT {n} : Term n := succ one

def choose_eval {n} (s a b:Term n) (e:Args n):evalTerm (chooseT s a b) e=if evalTerm s e=0 then evalTerm b e else evalTerm a e:=by
  unfold chooseT;rw [evalTerm,eval_vec3,choose_exact]

theorem le_eval {n} (a b:Term n) (e:Args n):evalTerm (leT a b) e=if evalTerm a e≤evalTerm b e then 1 else 0:=by
  unfold leT;rw [evalTerm,eval_vec2,le_exact]

theorem bit_eval {n} (a b:Term n) (e:Args n):evalTerm (bitT a b) e=evalTerm a e/2^evalTerm b e%2:=by
  unfold bitT;rw [evalTerm,eval_vec2,bitCode_exact];rfl

-- z,j,c,w,K,x. Only inspect the low bit of second-parent field of row j.
def tagBit : Term 6 := bitT (.var 2) (mul (.var 3) (succ (mul twoT (.var 1))))
def inBlock : Term 6 := mul (leT (mul (.var 5) (.var 4)) (.var 1))
  (leT (succ (.var 1)) (mul (succ (.var 5)) (.var 4)))
def scanStep : Code 6 := .compose (chooseT (.var 0) one (mul inBlock tagBit))
def scanLoop : Code 5 := iterCode (.compose z) scanStep (.compose one)
def tag (c w j:Nat):Nat:=c/2^(w*(2*j+1))%2

def scanState (c w K x:Nat)(j:Nat):Nat:=stage (.compose z) scanStep ![c,w,K,x] j

theorem step_exact (a j c w K x:Nat):evalCode scanStep (stepArgs a j ![c,w,K,x])=
    if a=0 then (if x*K≤j ∧ j<(x+1)*K then tag c w j else 0) else 1:=by
  let e:=stepArgs a j ![c,w,K,x]
  change evalTerm (chooseT (.var 0) one (mul inBlock tagBit)) e=_
  rw [choose_eval]
  change (if a=0 then evalTerm inBlock e * evalTerm tagBit e else 1)=_
  unfold inBlock tagBit
  change (if a=0 then evalTerm (leT (mul (.var 5) (.var 4)) (.var 1)) e * evalTerm (leT (succ (.var 1)) (mul (succ (.var 5)) (.var 4))) e * evalTerm (bitT (.var 2) (mul (.var 3) (succ (mul twoT (.var 1))))) e else 1)=_
  rw [le_eval,le_eval,bit_eval]
  change (if a=0 then (if x*K≤j then 1 else 0)*(if j+1≤(x+1)*K then 1 else 0)*tag c w j else 1)=_
  by_cases h:a=0 <;> by_cases hl:x*K≤j <;> by_cases hr:j+1≤(x+1)*K <;> simp [h,hl,hr,show (j<(x+1)*K)↔j+1≤(x+1)*K by omega]

theorem state_bit (c w K x j:Nat):scanState c w K x j≤1:=by
  cases j with
  | zero=>change 0≤1;omega
  | succ j=>
    change evalCode scanStep (stepArgs (scanState c w K x j) j ![c,w,K,x])≤1
    rw [step_exact]
    unfold tag
    split <;> (try split) <;> omega

theorem state_iff (c w K x j:Nat):scanState c w K x j=1 ↔ (∃ i : Nat, (i < j) ∧ (x * K ≤ i) ∧ (i < (x+1) * K) ∧ (tag c w i = 1)):=by
  induction j with
  | zero=>change 0=1↔_;simp
  | succ j ih=>
    change (evalCode scanStep (stepArgs (scanState c w K x j) j ![c,w,K,x])=1 ↔ _)
    rw [step_exact]
    have hb:=state_bit c w K x j
    constructor
    · intro h
      by_cases hz:scanState c w K x j=0
      · rw [if_pos hz] at h
        split at h
        · rename_i hh;exact ⟨j,by omega,hh.1,hh.2,h⟩
        · omega
      · have ho:scanState c w K x j=1:=by omega
        obtain ⟨i,hi,hh⟩:=ih.mp ho
        exact ⟨i,by omega,hh⟩
    · rintro ⟨i,hi,hl,hr,ht⟩
      by_cases hz:scanState c w K x j=0
      · have hij:i=j:=by
          by_contra hn
          have ho:=ih.mpr ⟨i,by omega,hl,hr,ht⟩
          omega
        subst i
        simp [hz,hl,hr,ht]
      · simp [hz]

theorem scan_exact (g c w K x:Nat):evalCode scanLoop (push g ![c,w,K,x])=scanState c w K x g.size:=by
  rw [scanLoop,iter_eval]
  · rfl
  · intro a;exact state_bit _ _ _ _ _

theorem scan_iff (g c w K x:Nat):evalCode scanLoop (push g ![c,w,K,x])=1 ↔ (∃ i : Nat, (i < g.size) ∧ (x * K ≤ i) ∧ (i < (x+1) * K) ∧ (tag c w i = 1)):=by
  rw [scan_exact,state_iff]

-- Outer loop emits actual fixed-width table in reverse x order,
-- using 2*z + one bit. Its full cost is polynomial in the PAID g clock.
-- z,j,g,c,w,K.
def innerBit : Term 6 := .app scanLoop ![.var 2,.var 3,.var 4,.var 5,.var 1]
def tableStep : Code 6 := .compose (add (mul twoT (.var 0)) innerBit)
def tableCap : Code 5 := .compose (sh (.var 0) one)
def tableLoop : Code 5 := iterCode (.compose z) tableStep tableCap
def liveCode : Code 4 := .compose (.app tableLoop ![.var 0,.var 0,.var 1,.var 2,.var 3])
def tableState (g c w K:Nat)(j:Nat):Nat:=stage (.compose z) tableStep ![g,c,w,K] j

theorem inner_exact (g c w K z j:Nat):evalTerm innerBit (stepArgs z j ![g,c,w,K])=scanState c w K j g.size:=by
  change evalCode scanLoop (fun i=>evalTerm (![.var 2,.var 3,.var 4,.var 5,.var 1] i) (stepArgs z j ![g,c,w,K]))=_
  have hv:(fun i=>evalTerm (![.var 2,.var 3,.var 4,.var 5,.var 1] i) (stepArgs z j ![g,c,w,K]))=push g ![c,w,K,j]:=by
    funext i;fin_cases i <;> rfl
  rw [hv,scan_exact]

theorem table_succ (g c w K j:Nat):tableState g c w K (j+1)=2*tableState g c w K j+scanState c w K j g.size:=by
  change 2*tableState g c w K j+evalTerm innerBit (stepArgs (tableState g c w K j) j ![g,c,w,K])=_
  rw [inner_exact]

theorem table_bound (g c w K j:Nat):tableState g c w K j<2^j:=by
  induction j with
  | zero=>change 0<1;decide
  | succ j ih=>rw [table_succ,pow_succ];have hb:=state_bit c w K j g.size;omega

theorem live_exact (g c w K:Nat):evalCode liveCode ![g,c,w,K]=tableState g c w K g.size:=by
  change evalCode tableLoop (fun i=>evalTerm (![.var 0,.var 0,.var 1,.var 2,.var 3] i) ![g,c,w,K])=_
  have hv:(fun i=>evalTerm (![.var 0,.var 0,.var 1,.var 2,.var 3] i) ![g,c,w,K])=push g ![g,c,w,K]:=by
    funext i;fin_cases i <;> rfl
  rw [hv,tableLoop,iter_eval]
  · rfl
  · intro a
    change tableState g c w K a.size≤2^(a.size*Nat.size 1)
    rw [Nat.size_one,Nat.mul_one]
    exact (table_bound _ _ _ _ _).le

theorem table_read (g c w K j x:Nat) (hx:x<j):
    tableState g c w K j/2^(j-1-x)%2=scanState c w K x g.size:=by
  induction j with
  | zero=>omega
  | succ j ih=>
    rw [table_succ]
    by_cases he:x=j
    · subst x
      rw [show j+1-1-j=0 by omega]
      simp only [pow_zero,Nat.div_one]
      have hb:=state_bit c w K j g.size
      omega
    · have hlt:x<j:=by omega
      rw [show j+1-1-x=(j-1-x)+1 by omega,Nat.pow_succ,Nat.mul_comm (2^(j-1-x)) 2,←Nat.div_div_eq_div_mul]
      have hb:=state_bit c w K j g.size
      rw [show (2*tableState g c w K j+scanState c w K j g.size)/2=tableState g c w K j by omega]
      exact ih hlt

theorem actual_read (g c w K x:Nat)(hx:x<g.size):
    evalCode liveCode ![g,c,w,K]/2^(g.size-1-x)%2=1 ↔ (∃ i : Nat, (i < g.size) ∧ (x * K ≤ i) ∧ (i < (x+1) * K) ∧ (tag c w i = 1)):=by
  rw [live_exact,table_read _ _ _ _ _ _ hx,state_iff]

#print axioms step_exact
#print axioms state_bit
#print axioms state_iff
#print axioms scan_exact
#print axioms scan_iff
#print axioms inner_exact
#print axioms table_succ
#print axioms table_bound
#print axioms live_exact
#print axioms table_read
#print axioms actual_read
end
end ATG.G2724
