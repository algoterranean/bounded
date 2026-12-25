import GuardedClosedSentence
import PaperIIIDeductiveLattice

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def liftRen (f : Nat→Nat) : Nat→Nat
  | 0=>0
  | i+1=>f i+1

theorem liftRen_fixed (f : Nat→Nat) (k : Nat) (hf : ∀ i,f i=i ↔ i<k) :
    ∀ i,liftRen f i=i ↔ i<k+1 := by
  intro i
  cases i with
  | zero=>simp [liftRen]
  | succ i=>simp [liftRen,hf]

theorem liftNN_ren (f : Nat→Nat) :
    liftNN (fun i=>NTerm.var (f i)) = fun i=>NTerm.var (liftRen f i) := by
  funext i
  cases i <;> rfl

theorem liftNN_id : liftNN NTerm.var=NTerm.var := by
  funext i
  cases i <;> rfl

theorem liftSN_ren (f : Nat→Nat) :
    liftSN (fun i=>NTerm.var (f i))=fun i=>NTerm.var (f i) := rfl

theorem liftSN_id : liftSN NTerm.var=NTerm.var := rfl

theorem liftSS_ren (f : Nat→Nat) : liftSS f=liftRen f := by
  funext i
  cases i <;> rfl

theorem liftRen_id : liftRen id=id := by
  funext i
  cases i <;> rfl

theorem liftSS_id : liftSS id=id := by
  funext i
  cases i <;> rfl

/-- Exact characterization of syntactic number- and string-renaming
    fixedness by the corresponding separate free-variable bounds. -/
theorem term_scoped_fixed (t : NTerm) (k l : Nat) (f g : Nat→Nat)
    (hf : ∀ i,f i=i ↔ i<k) (hg : ∀ i,g i=i ↔ i<l) :
    (subTerm (fun i=>NTerm.var (f i)) id t=t ∧ subTerm NTerm.var g t=t) ↔ termScoped k l t := by
  induction t with
  | var i=>simp [subTerm,termScoped,hf]
  | length i=>simp [subTerm,termScoped,hg]
  | zero | one=>simp [subTerm,termScoped]
  | add a b iha ihb=>simp only [subTerm,NTerm.add.injEq,termScoped,←iha,←ihb,and_and_and_comm]
  | mul a b iha ihb=>simp only [subTerm,NTerm.mul.injEq,termScoped,←iha,←ihb,and_and_and_comm]

theorem bounded_scoped_fixed (p : Formula) (k l : Nat) (f g : Nat→Nat)
    (hf : ∀ i,f i=i ↔ i<k) (hg : ∀ i,g i=i ↔ i<l) :
    (subBound (fun i=>NTerm.var (f i)) id p=p ∧ subBound NTerm.var g p=p) ↔ formulaScoped k l p := by
  induction p generalizing k l f g with
  | falsum | truth=>simp [subBound,formulaScoped]
  | eq a b | le a b=>
    simp only [subBound,Formula.eq.injEq,Formula.le.injEq,formulaScoped,
      ←term_scoped_fixed a k l f g hf hg,←term_scoped_fixed b k l f g hf hg,and_and_and_comm]
  | strEq a b=>simp [subBound,formulaScoped,hg]
  | bit a j=>
    simp only [subBound,Formula.bit.injEq,formulaScoped,id, and_true, true_and,hg,
      ←term_scoped_fixed a k l f g hf hg,and_assoc]
  | not p ih=>simpa only [subBound,Formula.not.injEq,formulaScoped] using ih k l f g hf hg
  | and p q ihp ihq | or p q ihp ihq | implies p q ihp ihq =>
    simp only [subBound,Formula.and.injEq,Formula.or.injEq,Formula.implies.injEq,formulaScoped,
      ←ihp k l f g hf hg,←ihq k l f g hf hg,and_and_and_comm]
  | allLE t p ih | someLE t p ih =>
    simp only [subBound,Formula.allLE.injEq,Formula.someLE.injEq,formulaScoped,liftNN_ren,liftNN_id,
      ←term_scoped_fixed t k l f g hf hg,←ih (k+1) l (liftRen f) g (liftRen_fixed f k hf) hg,and_and_and_comm]

theorem full_scoped_fixed (p : FullFormula) (k l : Nat) (f g : Nat→Nat)
    (hf : ∀ i,f i=i ↔ i<k) (hg : ∀ i,g i=i ↔ i<l) :
    (subst (fun i=>NTerm.var (f i)) id p=p ∧ subst NTerm.var g p=p) ↔ fullScoped k l p := by
  induction p generalizing k l f g with
  | bounded p=>simpa only [subst,FullFormula.bounded.injEq,fullScoped] using bounded_scoped_fixed p k l f g hf hg
  | falsum | truth=>simp [subst,fullScoped]
  | not p ih=>simpa only [subst,FullFormula.not.injEq,fullScoped] using ih k l f g hf hg
  | and p q ihp ihq | or p q ihp ihq | implies p q ihp ihq =>
    simp only [subst,FullFormula.and.injEq,FullFormula.or.injEq,FullFormula.implies.injEq,fullScoped,
      ←ihp k l f g hf hg,←ihq k l f g hf hg,and_and_and_comm]
  | allN p ih | someN p ih =>
    simpa only [subst,FullFormula.allN.injEq,FullFormula.someN.injEq,fullScoped,liftNN_ren,liftNN_id]
      using ih (k+1) l (liftRen f) g (liftRen_fixed f k hf) hg
  | allS p ih | someS p ih =>
    simpa only [subst,FullFormula.allS.injEq,FullFormula.someS.injEq,fullScoped,liftSN_ren,liftSN_id,liftSS_ren,liftSS_id,liftRen_id]
      using ih k (l+1) f (liftRen g) hf (liftRen_fixed g l hg)

theorem closed_iff_shiftStable (p : FullFormula) : fullScoped 0 0 p ↔ ShiftStable p := by
  unfold ShiftStable weakN weakS
  exact (full_scoped_fixed p 0 0 Nat.succ Nat.succ (by simp) (by simp)).symm

theorem universalClose_stable (p : FullFormula) : ShiftStable (universalClose p) :=
  (closed_iff_shiftStable _).mp (universalClose_closed p)

#print axioms term_scoped_fixed
#print axioms bounded_scoped_fixed
#print axioms full_scoped_fixed
#print axioms closed_iff_shiftStable
#print axioms universalClose_stable
end
end ATG.GuardedResourcePrograms
