import GuardedMixedClauses

/-! Literal finite propositional fragment of the Rev941 mixed-prime
resource profile theorem. Compatible false valuations imply actual
nonproof even at a cut equality via finite support shrink. The positive
fragment has a complete syntactic characterization. -/
namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedResourcePrograms
noncomputable section

inductive MixedExpr (I : Type) where
  | atom : I→MixedExpr I
  | truth : MixedExpr I
  | falsum : MixedExpr I
  | neg : MixedExpr I→MixedExpr I
  | and : MixedExpr I→MixedExpr I→MixedExpr I
  | or : MixedExpr I→MixedExpr I→MixedExpr I
  | imp : MixedExpr I→MixedExpr I→MixedExpr I

def MixedExpr.translate {I : Type} (A : I→FullFormula) : MixedExpr I→FullFormula
  | .atom i => A i
  | .truth=>.truth
  | .falsum=>.falsum
  | .neg p=>.not (p.translate A)
  | .and p q=>.and (p.translate A) (q.translate A)
  | .or p q=>.or (p.translate A) (q.translate A)
  | .imp p q=>.implies (p.translate A) (q.translate A)

def MixedExpr.eval {I : Type} (v : I→Prop) : MixedExpr I→Prop
  | .atom i=>v i
  | .truth=>True
  | .falsum=>False
  | .neg p=>¬p.eval v
  | .and p q=>p.eval v∧q.eval v
  | .or p q=>p.eval v∨q.eval v
  | .imp p q=>p.eval v→q.eval v

def MixedExpr.positive {I : Type} : MixedExpr I→Prop
  | .atom _ | .truth | .falsum=>True
  | .neg _ | .imp _ _=>False
  | .and p q | .or p q=>p.positive∧q.positive

theorem MixedExpr.eval_holds {I : Type} (M : Model) (n : NEnv M) (s : SEnv M)
    (A : I→FullFormula) (v : I→Prop) (H : ∀ i,Holds M n s (A i) ↔ v i)
    (e : MixedExpr I) :
    Holds M n s (e.translate A)↔e.eval v := by
  induction e with
  | atom i=>exact H i
  | truth | falsum=>rfl
  | neg p ih=>exact not_congr ih
  | and p q ihp ihq=>exact and_congr ihp ihq
  | or p q ihp ihq=>exact or_congr ihp ihq
  | imp p q ihp ihq=>exact imp_congr ihp ihq

theorem MixedExpr.positive_derives {I : Type} (T : Theory) (A : I→FullFormula)
    (v : I→Prop) (H : ∀ i,v i→Provable T (A i)) (e : MixedExpr I)
    (hp : e.positive) (hv : e.eval v) : Provable T (e.translate A) := by
  induction e with
  | atom i=>exact H i hv
  | truth=>exact .truthI
  | falsum=>exact hv.elim
  | neg | imp=>exact hp.elim
  | and p q ihp ihq=>exact .andI (ihp hp.1 hv.1) (ihq hp.2 hv.2)
  | or p q ihp ihq=>
    rcases hv with h|h
    · exact .orIL (ihp hp.1 h)
    · exact .orIR (ihq hp.2 h)

/-- An admissible finite valuation: every source grant is true; a true
atom of either prime has strictly smaller rate than any false atom of
the same prime. Identical rates and all positive powers therefore
cannot receive inconsistent truth assignments. -/
def CompatibleValuation {I : Type} (s t : ℝ) (A : I→SideProbe) (v : I→Prop) : Prop :=
  (∀ i,sideAdmitted s t (A i)→v i) ∧
  (∀ i j,(A i).1=(A j).1→v i→¬v j→(A i).2.rate<(A j).2.rate)

/-- Every compatible countervaluation refutes provability of an
arbitrary finite propositional expression of literal modular grants.
Even a false atom exactly on the open source boundary is allowed.
The exact finite-support proof, not an assumed full model at equality,
is refuted by one actual bounded arithmetic model. -/
theorem mixed_countervaluation_nonproof {I : Type} [Fintype I]
    (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t : ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1)
    (A : I→SideProbe) (v : I→Prop) (hv : CompatibleValuation s t A v)
    (e : MixedExpr I) (he : ¬e.eval v) :
    ¬Provable (closedTwoPrime p q s t 0) (e.translate (fun i=>sideGrant p q (A i))) := by
  classical
  intro hD
  obtain ⟨S,T,hS,hT,hsS,htT,hproof⟩:=closed_proof_shrink p q hs ht _ hD
  let pos (b : Bool) : Finset Probe :=
    (Finset.univ.filter (fun i : I=>(A i).1=b ∧ v i)).image (fun i=>(A i).2)
  let neg (b : Bool) : Finset Probe :=
    (Finset.univ.filter (fun i : I=>(A i).1=b ∧ ¬v i)).image (fun i=>(A i).2)
  have hneg (b : Bool) (z : Probe) (hz : z∈neg b) :
      (if b then T else S)<z.rate := by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    have hi' := (Finset.mem_filter.mp hi).2
    have hh : ¬sideAdmitted s t (A i) := fun ha=>hi'.2 (hv.1 _ ha)
    have hh' : (if b then t else s)≤(A i).2.rate := by
      apply le_of_not_gt
      simpa [sideAdmitted,hi'.1] using hh
    cases b <;> simp only [if_true,if_false,Bool.false_eq_true] at hh' ⊢
    · exact hsS.trans_le hh'
    · exact htT.trans_le hh'
  have hsep (b : Bool) (x : Probe) (hx : x∈pos b) (y : Probe) (hy : y∈neg b) :
      x.rate<y.rate := by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    exact hv.2 i j (hi'.1.trans hj'.1.symm) hi'.2 hj'.2
  have H₁ : AxisCompatible S (pos false) (neg false) := ⟨hneg false,hsep false⟩
  have H₂ : AxisCompatible T (pos true) (neg true) := ⟨hneg true,hsep true⟩
  obtain ⟨M,hM,⟨w⟩,hp,hn,hq,hm⟩:=finite_twoPrime_pattern p q hpq hS.le hT.le
    (hsS.trans_le hs1) (htT.trans_le ht1) hS.le hT.le _ _ _ _ H₁ H₂
  let n : NEnv M := fun _=>M.zero
  let ss : SEnv M := fun _=>w
  have hval (i : I) : Holds M n ss (sideGrant p q (A i))↔v i := by
    cases hb:(A i).1
    · constructor
      · intro H
        by_contra hd
        have hz : (A i).2∈neg false := Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hd⟩)
        exact hn _ hz n ss (by simpa [sideGrant,hb] using H)
      · intro H
        have hz : (A i).2∈pos false := Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,H⟩)
        simpa [sideGrant,hb] using hp _ hz n ss
    · constructor
      · intro H
        by_contra hd
        have hz : (A i).2∈neg true := Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hd⟩)
        exact hm _ hz n ss (by simpa [sideGrant,hb] using H)
      · intro H
        have hz : (A i).2∈pos true := Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,H⟩)
        simpa [sideGrant,hb] using hq _ hz n ss
  exact he ((e.eval_holds M n ss _ v hval).mp (sound hproof M hM n ss (by simp [ContextHolds])))

/-- Exact proof spectrum for every monotone Boolean expression of
finitely many selected modular atoms, including cutoff equality. -/
theorem mixed_positive_exact {I : Type} [Fintype I]
    (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t : ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1)
    (A : I→SideProbe) (e : MixedExpr I) (he : e.positive) :
    Provable (closedTwoPrime p q s t 0) (e.translate (fun i=>sideGrant p q (A i))) ↔
      e.eval (fun i=>sideAdmitted s t (A i)) := by
  constructor
  · intro h
    by_contra! hf
    apply mixed_countervaluation_nonproof p q hpq hs ht hs1 ht1 A
      (fun i=>sideAdmitted s t (A i)) ?_ e hf h
    refine ⟨fun i=>id,fun i j h htrue hfalse=>?_⟩
    change (A i).2.rate < (if (A i).1 then t else s) at htrue
    change ¬((A j).2.rate < (if (A j).1 then t else s)) at hfalse
    rw [←h] at hfalse
    exact htrue.trans_le (le_of_not_gt hfalse)
  · intro h
    exact e.positive_derives _ _ (fun i=>sideAdmitted s t (A i))
      (fun i hi=>.axiomOf (sideGrant_ax p q s t 0 (A i) hi)) he h

#print axioms MixedExpr.eval_holds
#print axioms MixedExpr.positive_derives
#print axioms mixed_countervaluation_nonproof
#print axioms mixed_positive_exact
end
end ATG.GuardedDualPrograms
