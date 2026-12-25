import ArbitraryFieldChecks

/-! Actual finite Boolean gate-tree approximation over Fp. Every wide gate
has a common padded fan-in K; all gates may reuse the SAME r×K coefficient
array. No input-dependent random pivot, and no independent seed per gate.
Local error estimates and true-input union bound are sufficient. -/
namespace ATG.BooleanFieldApprox
open MvPolynomial BigOperators ATG.ArbitraryFieldChecks ATG.PolynomialApproxComposition
noncomputable section

variable (p : Nat) [Fact p.Prime]
variable {K r : Nat} {α : Type*}

abbrev Seed (p r K : Nat) := Probe p r (Fin K)

inductive Network (p K : Nat) [Fact p.Prime] (α : Type*) where
  | const : Bool → Network p K α
  | input : α → Network p K α
  | neg : Network p K α → Network p K α
  | any : (Fin K → Network p K α) → Network p K α
  | all : (Fin K → Network p K α) → Network p K α
  | modp : ZMod p → (Fin K → Network p K α) → Network p K α

def andTruth (x : Fin K→ZMod p) : ZMod p := 1-trueOr p (fun i=>1-x i)
def modTruth (a : ZMod p) (x : Fin K→ZMod p) : ZMod p := if (∑ i,x i)=a then 1 else 0

def andPoly (A : Seed p r K) : MvPolynomial (Fin K) (ZMod p) :=
  1 - subPoly (fun i=>1-X i) (wideOr p A)

def modPoly (a : ZMod p) : MvPolynomial (Fin K) (ZMod p) :=
  1 - ((∑ i,X i)-C a)^(p-1)

theorem and_eval (A : Seed p r K) (x : Fin K→ZMod p) :
    eval x (andPoly p A)=1-eval (fun i=>1-x i) (wideOr p A) := by
  simp [andPoly,subPoly_eval]

theorem sub_degree {ι : Type*} (f : MvPolynomial ι (ZMod p)) :
    (1-f).totalDegree≤f.totalDegree := by
  rw [sub_eq_add_neg]
  exact (totalDegree_add _ _).trans (by simp)

theorem and_degree (A : Seed p r K) :
    (andPoly p A).totalDegree≤r*(p-1) := by
  unfold andPoly
  apply (sub_degree p _).trans
  refine (subPoly_degree _ _ 1 (fun i=>?h)).trans ?_
  case h => exact (sub_degree p (X i)).trans (by simp)
  simp [wideOr_degree p A]

theorem mod_exact (a : ZMod p) (x : Fin K→ZMod p) :
    eval x (modPoly p a) = modTruth p a x := by
  simp only [modPoly,modTruth,map_sub,map_one,map_pow,map_sum,eval_X,eval_C,
    ATG.FiniteFieldChecks.indicator_value,sub_eq_zero]
  by_cases h : ∑ i,x i=a <;> simp [h]

theorem mod_degree (a : ZMod p) :
    (modPoly (K:=K) p a).totalDegree≤p-1 := by
  apply (sub_degree p _).trans
  refine (totalDegree_pow _ _).trans ?_
  change (p-1)*(∑ i,X i - C a : MvPolynomial (Fin K) (ZMod p)).totalDegree ≤ p-1
  have hm : (∑ i,X i - C a : MvPolynomial (Fin K) (ZMod p)).totalDegree≤1 := by
    rw [sub_eq_add_neg]
    apply (totalDegree_add _ _).trans
    simp only [totalDegree_neg,totalDegree_C]
    exact max_le (totalDegree_finsetSum_le (fun i _=>by simp)) (by omega)
  simpa using Nat.mul_le_mul_left (p-1) hm

def lower : Network p K α → Tree (ZMod p) (Seed p r K) α
  | .const b => .const (if b then 1 else 0)
  | .input i => .input i
  | .neg t => .gate 1 (fun x=>1-x 0) (fun _=>1-X 0) (fun _=>lower t)
  | .any f => .gate K (trueOr p) (wideOr p) (fun i=>lower (f i))
  | .all f => .gate K (andTruth p) (andPoly p) (fun i=>lower (f i))
  | .modp a f => .gate K (modTruth p a) (fun _=>modPoly p a) (fun i=>lower (f i))

def depth : Network p K α → Nat
  | .const _ | .input _ => 0
  | .neg t => depth t+1
  | .any f | .all f => (Finset.univ.sup (fun i=>depth (f i)))+1
  | .modp _ f => (Finset.univ.sup (fun i=>depth (f i)))+1

theorem degreeBound_mono {F S β : Type*} [Field F] (s : S) (L : Nat)
    (d e : Nat) (t : Tree F S β) (h : d≤e) :
    degreeBound s L d t → degreeBound s L e t := by
  induction t generalizing d e with
  | const | input => cases d <;> cases e <;> simp [degreeBound]
  | gate k f P c ih =>
    intro hD
    cases d with
    | zero => exact False.elim hD
    | succ d =>
      cases e with
      | zero => omega
      | succ e => exact ⟨hD.1,fun i=>ih i d e (by omega) (hD.2 i)⟩

theorem network_degree_bound (R : Seed p r K) (hr : 0<r) (N : Network p K α) :
    degreeBound R (r*(p-1)) (depth p N) (lower (r:=r) p N) := by
  have hL : p-1≤r*(p-1) := by simpa using Nat.mul_le_mul_right (p-1) hr
  have h1 : 1≤r*(p-1) := by
    have hp := (Fact.out : p.Prime).two_le
    omega
  induction N with
  | const | input => trivial
  | neg t ih => exact ⟨(sub_degree p (X 0)).trans (by simpa using h1),fun _=>ih⟩
  | any f ih =>
    refine ⟨wideOr_degree p R,?_⟩
    intro i
    exact degreeBound_mono R (r*(p-1)) _ _ _
      (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)) (ih i)
  | all f ih =>
    refine ⟨and_degree p R,?_⟩
    intro i
    exact degreeBound_mono R (r*(p-1)) _ _ _
      (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)) (ih i)
  | modp a f ih =>
    refine ⟨(mod_degree (K:=K) p a).trans hL,?_⟩
    intro i
    exact degreeBound_mono R (r*(p-1)) _ _ _
      (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)) (ih i)

theorem wideOr_bound (x : Fin K→ZMod p) :
    (by classical exact
      (Finset.univ.filter (fun A : Seed p r K=>eval x (wideOr p A)≠trueOr p x)).card)
      ≤ Fintype.card (Seed p r K)/p^r := by
  classical
  by_cases h : ∃ j,x j≠0
  · exact (Nat.le_div_iff_mul_le (by exact pow_pos (Fact.out : p.Prime).pos _)).mpr
      (le_of_eq (wideOr_error_count p x h))
  · have hz : ∀ j,x j=0 := by simpa using h
    simp [wideOr_zero p _ _ hz]

theorem and_bound (x : Fin K→ZMod p) :
    (by classical exact
      (Finset.univ.filter (fun A : Seed p r K=>eval x (andPoly p A)≠andTruth p x)).card)
      ≤ Fintype.card (Seed p r K)/p^r := by
  classical
  have h : (Finset.univ.filter (fun A : Seed p r K=>eval x (andPoly p A)≠andTruth p x)) =
    Finset.univ.filter (fun A=>eval (fun j=>1-x j) (wideOr p A)≠trueOr p (fun j=>1-x j)) := by
      ext A
      simp [and_eval,andTruth]
  rw [h]
  exact wideOr_bound p _

theorem network_local_error (x : α→ZMod p) (N : Network p K α) :
    localErrorBound x (Fintype.card (Seed p r K)/p^r) (lower (r:=r) p N) := by
  classical
  induction N with
  | const | input => trivial
  | neg t ih =>
    constructor
    · simp
    · exact fun _=>ih
  | any f ih =>
    refine ⟨?_,ih⟩
    convert wideOr_bound (K:=K) (r:=r) p (fun i=>trueValue x (lower (r:=r) p (f i))) using 1
    congr 1
    ext R
    simp
  | all f ih =>
    refine ⟨?_,ih⟩
    convert and_bound (K:=K) (r:=r) p (fun i=>trueValue x (lower (r:=r) p (f i))) using 1
    congr 1
    ext R
    simp
  | modp a f ih =>
    constructor
    · simp [mod_exact]
    · exact ih

theorem network_error_count (x : α→ZMod p) (N : Network p K α) :
    (by classical exact
      (Finset.univ.filter (fun R : Seed p r K=>
        eval x (approximation R (lower (r:=r) p N)) ≠ trueValue x (lower (r:=r) p N))).card)
    ≤ (Fintype.card (Seed p r K)/p^r) * internalCount (lower (r:=r) p N) :=
  by
    classical
    convert error_count x _ (lower (r:=r) p N) (network_local_error (r:=r) p x N) using 1
    congr 1
    ext R
    simp


/-- A normalized cardinal form for a finite sample predicate. -/
def countWhere {β : Type*} (s : Finset β) (f : β→Prop) : Nat := by
  classical
  exact (s.filter f).card

theorem count_sum {β : Type*} (s : Finset β) (f : β→Prop) :
    countWhere s f = (by classical exact ∑ b ∈ s, if f b then (1:Nat) else 0) := by
  classical
  exact (Finset.sum_boole f s).symm

/-- Double counting picks ONE seed for the whole finite input set.
The error bound uses only the pointwise count hypothesis. -/
theorem choose_seed {I S : Type*} [Fintype S] [Nonempty S]
    (X : Finset I) (bad : I→S→Prop) (E : Nat)
    (h : ∀ x∈X,countWhere Finset.univ (bad x)≤E) :
    ∃ s : S, countWhere X (fun x=>bad x s)*Fintype.card S ≤ X.card*E := by
  classical
  have hsum : (∑ s : S,countWhere X (fun x=>bad x s))≤X.card*E := by
    calc
      (∑ s : S,countWhere X (fun x=>bad x s)) =
          ∑ x ∈ X,countWhere Finset.univ (bad x) := by
        simp only [count_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ _x ∈ X,E := Finset.sum_le_sum h
      _ = X.card*E := by simp
  by_contra! hn
  have hlt := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) (f:=fun _ : S=>X.card*E)
    (g:=fun s=>countWhere X (fun x=>bad x s)*Fintype.card S)
    Finset.univ_nonempty (fun i _=>hn i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.sum_mul] at hlt
  have hle := Nat.mul_le_mul_right (Fintype.card S) hsum
  change Fintype.card S * (X.card*E) < _ at hlt
  rw [Nat.mul_comm (Fintype.card S)] at hlt
  exact (not_lt_of_ge hle) hlt

theorem one_seed_network (X : Finset (α→ZMod p)) (N : Network p K α)
    (hr : 0<r) :
    ∃ R : Seed p r K,
      (approximation R (lower (r:=r) p N)).totalDegree ≤ (r*(p-1))^(depth p N) ∧
      countWhere X (fun x=>eval x (approximation R (lower (r:=r) p N)) ≠
        trueValue x (lower (r:=r) p N)) * p^r ≤ X.card * internalCount (lower (r:=r) p N) := by
  classical
  let bad := fun x R=>eval x (approximation R (lower (r:=r) p N)) ≠ trueValue x (lower (r:=r) p N)
  let M := Fintype.card (Seed p r K)
  let q := p^r
  let G := internalCount (lower (r:=r) p N)
  obtain ⟨R,hR⟩ := choose_seed X bad (M/q*G) (fun x hx=>by
    unfold countWhere
    convert network_error_count (r:=r) p x N using 1
    congr 1
    ext R
    simp [bad])
  refine ⟨R,?_,?_⟩
  · have hp := (Fact.out : p.Prime).two_le
    have h1 : 1≤r*(p-1) := by
      have h := Nat.mul_le_mul_right (p-1) hr
      omega
    exact approximation_degree _ _ _ _ (network_degree_bound p R hr N) h1
  · change countWhere X (fun x=>bad x R)*q≤X.card*G
    have hM : 0<M := Fintype.card_pos
    have hq := Nat.div_mul_le_self M q
    have hh : countWhere X (fun x=>bad x R)*M ≤ X.card*(M/q*G) := hR
    have hmul := Nat.mul_le_mul_right q hh
    have hdiv : X.card*(M/q*G)*q≤X.card*G*M := by
      calc
        _ = X.card*G*(M/q*q) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hq
    have he := hmul.trans hdiv
    rw [show countWhere X (fun x=>bad x R)*M*q =
      (countWhere X (fun x=>bad x R)*q)*M by ac_rfl] at he
    exact Nat.le_of_mul_le_mul_right he hM

#print axioms and_eval
#print axioms sub_degree
#print axioms and_degree
#print axioms mod_exact
#print axioms mod_degree
#print axioms degreeBound_mono
#print axioms network_degree_bound
#print axioms wideOr_bound
#print axioms and_bound
#print axioms network_local_error
#print axioms network_error_count
#print axioms count_sum
#print axioms choose_seed
#print axioms one_seed_network
end
end ATG.BooleanFieldApprox
