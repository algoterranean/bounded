import GuardedRationalSeed
import PaperIIICNExponentStd

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.CoordinateResourcePrograms ATG.BoundedSelectorEval
open PaperI.NativeFormula ATGPaperIIICNExponent ATGPaperIIIPureBitLength ATGPaperIIIModEntail ATGPaperIIICNExponentStd
noncomputable section

def fixedPow (x : E) : Nat → E
  | 0 => one
  | k+1 => mul (fixedPow x k) x

theorem fixedPow_eval (x : E) (k d : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    evalTerm listModel n s (fixedPow x k d) = (show Nat from evalTerm listModel n s (x d))^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (show Nat from evalTerm listModel n s (fixedPow x k d)) * (show Nat from evalTerm listModel n s (x d)) = _
    rw [ih,pow_succ]

/-- Free selected number r at 0, host base n+2 at 1. All quantified witnesses
are ordinary bounded-number variables; no extra seed or numeric operation. -/
def targetFormula (B L q : Nat) : Formula :=
  let r := free 0
  let x := free 1
  (existsN x fun t=>existsN x fun u=>existsN x fun v=>
    PaperI.NativeFormula.and (eq (add u (numeral 2)) x)
      (PaperI.NativeFormula.and (GraphAt cnExp (fixedPow t L) u)
        (PaperI.NativeFormula.and (GraphAt cnExp (fixedPow t B) v)
          (eq (add v (numeral q)) r)))) 0

def targetTerm (B L q : Nat) : GProgram :=
  .select (.var 0) (targetFormula B L q) (.consN .base .nilN) .nilS

theorem target_formula_exact (B L q : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (targetFormula B L q) ↔
      ∃ t≤(show Nat from n 1),∃ u≤(show Nat from n 1),∃ v≤(show Nat from n 1),
        u+2=n 1 ∧ u=2^(t^L) ∧ v=2^(t^B) ∧ v+q=n 0 := by
  simp only [targetFormula,existsN,PaperI.NativeFormula.and,eq,free,add,Eval,push,evalTerm,
    listModel,numeral,eval_natTerm_expanded]
  simp only [graphAt_eval,evalTerm,push]
  constructor
  · rintro ⟨t,ht,u,hu,v,hv,hux,hL,hB,hr⟩
    change Rel listModel cnExp s (evalTerm listModel (push v (push u (push t n))) s
      (fixedPow (fun e=>NTerm.var (e-1)) L 3)) u at hL
    change Rel listModel cnExp s (evalTerm listModel (push v (push u (push t n))) s
      (fixedPow (fun e=>NTerm.var (e-1)) B 3)) v at hB
    rw [fixedPow_eval] at hL hB
    change Rel listModel cnExp s (t^L) u at hL
    change Rel listModel cnExp s (t^B) v at hB
    exact ⟨t,ht,u,hu,v,hv,hux,(cnExp_standard_exact _ _ s).1 hL,(cnExp_standard_exact _ _ s).1 hB,hr⟩
  · rintro ⟨t,ht,u,hu,v,hv,hux,hL,hB,hr⟩
    refine ⟨t,ht,u,hu,v,hv,hux,?_,?_,hr⟩
    · change Rel listModel cnExp s (evalTerm listModel (push v (push u (push t n))) s
        (fixedPow (fun e=>NTerm.var (e-1)) L 3)) u
      rw [fixedPow_eval]
      exact (cnExp_standard_exact _ _ s).2 hL
    · change Rel listModel cnExp s (evalTerm listModel (push v (push u (push t n))) s
        (fixedPow (fun e=>NTerm.var (e-1)) B 3)) v
      rw [fixedPow_eval]
      exact (cnExp_standard_exact _ _ s).2 hB

theorem targetTerm_at (m : Nat) (H : Nat→Nat) (B L q t : Nat) (X : List Bool)
    (hL : 0<L) (hr : 2^(t^B)+q≤2^(t^L)+2) :
    getN (run m H (2^(t^L)) X (targetTerm B L q))=2^(t^B)+q := by
  let n := 2^(t^L)
  let N : Nat→Nat := fun j=> ([n+2] : List Nat).getD j 0
  let s : Nat→List Bool := fun _=>[]
  change select (.var 0) (targetFormula B L q) N s = _
  have hExists : Eval raw N s (.someLE (.var 0) (targetFormula B L q)) := by
    change ∃ w,w≤n+2 ∧ Eval listModel (push w N) s (targetFormula B L q)
    refine ⟨2^(t^B)+q,hr,?_⟩
    apply (target_formula_exact _ _ _ _ _).2
    change ∃ t'≤n+2,∃ u≤n+2,∃ v≤n+2,u+2=n+2 ∧ u=2^(t'^L) ∧ v=2^(t'^B) ∧ v+q=2^(t^B)+q
    have ht : t≤n+2 := by
      have hp : t≤t^L := by
        cases t with
        | zero => exact Nat.zero_le _
        | succ t => simpa using Nat.pow_le_pow_right (by omega : 0<t+1) (show 1≤L by omega)
      exact (hp.trans (Nat.lt_pow_self (by decide : 1<2)).le).trans (by omega)
    exact ⟨t,ht,n,by omega,2^(t^B),by omega,rfl,rfl,rfl,rfl⟩
  have hc := select_correct _ _ _ _ hExists
  let r := select (.var 0) (targetFormula B L q) N s
  change Eval listModel (push r N) s _ at hc
  obtain ⟨t',_,u,_,v,_,hu,hL',hB',hr'⟩ := (target_formula_exact _ _ _ _ _).1 hc
  change u+2=n+2 at hu
  change v+q=r at hr'
  have hnu : u=n := by omega
  have hpow : 2^(t^L)=2^(t'^L) := by rw [hnu] at hL'; exact hL'
  have ht' : t=t' := (Nat.pow_left_inj hL.ne').1 (Nat.pow_right_injective (by decide : 2≤2) hpow)
  subst t'
  omega

#print axioms target_formula_exact
#print axioms targetTerm_at
end
end ATG.GuardedResourcePrograms
