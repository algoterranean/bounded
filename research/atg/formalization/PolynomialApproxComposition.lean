import Mathlib.Algebra.MvPolynomial.Degrees

/-! Polynomial substitution and finite common-seed error counting.
The network below is a literal finite tree; DAGs may share subtrees
when a separate graph-to-tree/resource bound is supplied. Local error
events are evaluated on TRUE children, not on adaptive erroneous outputs.
Independence between the local random approximants is unnecessary for
the union bound. -/
namespace ATG.PolynomialApproxComposition
open MvPolynomial BigOperators
noncomputable section

variable {F : Type*} [Field F]
variable {α β : Type*}

def subPoly (g : α → MvPolynomial β F) (P : MvPolynomial α F) : MvPolynomial β F :=
  MvPolynomial.eval₂Hom C g P

theorem subPoly_eval (g : α → MvPolynomial β F) (P : MvPolynomial α F) (x : β → F) :
    eval x (subPoly g P) = eval (fun i=>eval x (g i)) P := by
  unfold subPoly
  rw [map_eval₂Hom]
  have he : (eval x).comp C = RingHom.id F := by
    ext a
    simp
  rw [he]
  rfl

theorem subPoly_degree (g : α → MvPolynomial β F) (P : MvPolynomial α F)
    (D : Nat) (hg : ∀ i,(g i).totalDegree≤D) :
    (subPoly g P).totalDegree≤P.totalDegree*D := by
  classical
  unfold subPoly
  have hh : eval₂Hom C g P =
      ∑ m ∈ P.support, eval₂Hom C g (monomial m (coeff m P)) := by
    rw [← map_sum]
    exact congrArg (eval₂Hom C g) P.as_sum
  rw [hh]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C,zero_add]
  unfold Finsupp.prod
  apply (totalDegree_finset_prod _ _).trans
  calc
    (∑ i ∈ m.support, ((g i)^(m i)).totalDegree) ≤
        ∑ i ∈ m.support, m i*D := by
      apply Finset.sum_le_sum
      intro i hi
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ = (∑ i ∈ m.support,m i)*D := by rw [Finset.sum_mul]
    _ ≤ P.totalDegree*D := Nat.mul_le_mul_right D (le_totalDegree hm)

/-- A genuine tree with a finite local polynomial at every gate and a
truth function on its finite child tuple. The seed space can be shared
globally; no stochastic independence is assumed below. -/
inductive Tree (F S α : Type*) [Field F] : Type _ where
  | const : F → Tree F S α
  | input : α → Tree F S α
  | gate : (k : Nat) → ((Fin k → F) → F) →
      (S → MvPolynomial (Fin k) F) → (Fin k → Tree F S α) → Tree F S α

variable {S : Type*}

def trueValue (x : α → F) : Tree F S α → F
  | .const c => c
  | .input i => x i
  | .gate _ f _ t => f (fun i=>trueValue x (t i))

def approximation (s : S) : Tree F S α → MvPolynomial α F
  | .const c => C c
  | .input i => X i
  | .gate _ _ P t => subPoly (fun i=>approximation s (t i)) (P s)

def goodAtTrue (x : α → F) (s : S) : Tree F S α → Prop
  | .const _ | .input _ => True
  | .gate _ f P t =>
      eval (fun i=>trueValue x (t i)) (P s)=f (fun i=>trueValue x (t i)) ∧
        ∀ i,goodAtTrue x s (t i)

theorem global_good (x : α → F) (s : S) (t : Tree F S α) (h : goodAtTrue x s t) :
    eval x (approximation s t)=trueValue x t := by
  induction t with
  | const | input => simp [approximation,trueValue]
  | gate k f P t ih =>
    simp only [approximation,trueValue,subPoly_eval]
    have he : (fun i=>eval x (approximation s (t i)))=(fun i=>trueValue x (t i)) :=
      funext fun i=>ih i (h.2 i)
    rw [he]
    exact h.1

/-- A bound on depth and every local gate degree, parameterized by
actual seed and positive local degree budget L. -/
def degreeBound (s : S) (L : Nat) : Nat → Tree F S α → Prop
  | 0,.const _ | 0,.input _ => True
  | 0,.gate .. => False
  | _+1,.const _ | _+1,.input _ => True
  | d+1,.gate _ _ P t => (P s).totalDegree≤L ∧ ∀ i,degreeBound s L d (t i)

theorem approximation_degree (L : Nat) (s : S) (d : Nat)
    (t : Tree F S α) (h : degreeBound s L d t) (hL : 1≤L) :
    (approximation s t).totalDegree≤L^d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | const | input => simp [approximation]
    | gate => exact False.elim h
  | succ d ih =>
    cases t with
    | const => simp [approximation]
    | input =>
      simp only [approximation,totalDegree_X]
      exact Nat.one_le_iff_ne_zero.mpr (by exact pow_ne_zero _ (by omega))
    | gate k f P t =>
      change (P s).totalDegree ≤ L ∧ _ at h
      refine (subPoly_degree _ _ (L^d) (fun i=>ih (t i) (h.2 i))).trans ?_
      rw [pow_succ, Nat.mul_comm (L^d)]
      exact Nat.mul_le_mul_right _ h.1

/-- A common finite set of bad seeds is obtained by the union of local
true-input failures and child bad sets, charged once per tree occurrence. -/
def badSeeds [Fintype S] (x : α → F) : Tree F S α → Finset S
  | .const _ | .input _ => ∅
  | .gate k f P t => by
    classical
    exact (Finset.univ.filter (fun s=>eval (fun i=>trueValue x (t i)) (P s) ≠
      f (fun i=>trueValue x (t i)))) ∪ (Finset.univ.biUnion (fun i : Fin k=>badSeeds x (t i)))

theorem outside_bad_good [Fintype S] (x : α → F) (s : S) (t : Tree F S α)
    (h : s∉badSeeds x t) : goodAtTrue x s t := by
  classical
  induction t with
  | const | input => trivial
  | gate k f P t ih =>
    have hh : ¬ (eval (fun i=>trueValue x (t i)) (P s) ≠ f (fun i=>trueValue x (t i))) ∧
        ∀ i,s∉badSeeds x (t i) := by
      simpa [badSeeds,not_or,Finset.mem_biUnion] using h
    exact ⟨not_not.mp hh.1,fun i=>ih i (hh.2 i)⟩

def internalCount : Tree F S α → Nat
  | .const _ | .input _ => 0
  | .gate _ _ _ t => 1+∑ i,internalCount (t i)

def localErrorBound [Fintype S] (x : α → F) (E : Nat) : Tree F S α → Prop
  | .const _ | .input _ => True
  | .gate k f P t => by
    classical
    exact (Finset.univ.filter (fun s=>eval (fun i=>trueValue x (t i)) (P s) ≠
      f (fun i=>trueValue x (t i)))).card≤E ∧ ∀ i,localErrorBound x E (t i)

theorem badSeeds_card [Fintype S] (x : α → F) (E : Nat) (t : Tree F S α)
    (h : localErrorBound x E t) : (badSeeds x t).card ≤ E*internalCount t := by
  classical
  induction t with
  | const | input => simp [badSeeds,internalCount]
  | gate k f P t ih =>
    simp only [badSeeds,internalCount]
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add h.1 (Finset.card_biUnion_le.trans ?_)).trans
    · rw [Nat.mul_add,Nat.mul_one,Finset.mul_sum]
    · exact Finset.sum_le_sum (fun i _=>ih i (h.2 i))

theorem error_count [Fintype S] (x : α → F) (E : Nat) (t : Tree F S α)
    (h : localErrorBound x E t) :
    (by classical exact
      (Finset.univ.filter (fun s=>eval x (approximation s t)≠trueValue x t)).card) ≤
      E*internalCount t := by
  classical
  apply le_trans (Finset.card_le_card (s:=(Finset.univ.filter _)) (t:=badSeeds x t) ?_)
    (badSeeds_card x E t h)
  intro s hs
  by_contra hn
  exact (Finset.mem_filter.mp hs).2 (global_good x s t (outside_bad_good x s t hn))

#print axioms subPoly_eval
#print axioms subPoly_degree
#print axioms global_good
#print axioms approximation_degree
#print axioms outside_bad_good
#print axioms badSeeds_card
#print axioms error_count
end
end ATG.PolynomialApproxComposition
