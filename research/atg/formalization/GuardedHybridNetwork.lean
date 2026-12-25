import GuardedPrefixSmallGate
import OppositeModNetwork

namespace ATG.GuardedHybridNetwork
open MvPolynomial BigOperators ATG.ArbitraryFieldChecks ATG.PolynomialApproxComposition
open ATG.BooleanFieldApprox ATG.GuardedPrefixTruthTable ATG.BooleanTensorLower
noncomputable section
variable (p : Nat) [Fact p.Prime]
variable {K H r : Nat} {α : Type*}

inductive Network (p K H : Nat) [Fact p.Prime] (α : Type*) where
  | const : Bool → Network p K H α
  | input : α → Network p K H α
  | neg : Network p K H α → Network p K H α
  | any : (Fin K → Network p K H α) → Network p K H α
  | all : (Fin K → Network p K H α) → Network p K H α
  | modp : ZMod p → (Fin K → Network p K H α) → Network p K H α

  | table : ((Fin H→Bool)→Bool) → (Fin H → Network p K H α) → Network p K H α

def lower : Network p K H α → Tree (ZMod p) (Seed p r K) α
  | .const b => .const (if b then 1 else 0)
  | .input i => .input i
  | .neg t => .gate 1 (fun x=>1-x 0) (fun _=>1-X 0) (fun _=>lower t)
  | .any f => .gate K (trueOr p) (wideOr p) (fun i=>lower (f i))
  | .all f => .gate K (andTruth p) (andPoly p) (fun i=>lower (f i))
  | .modp a f => .gate K (modTruth p a) (fun _=>modPoly p a) (fun i=>lower (f i))
  | .table f c => smallGate f (fun i=>lower (c i))

def depth : Network p K H α → Nat
  | .const _ | .input _ => 0
  | .neg t => depth t+1
  | .any f | .all f => (Finset.univ.sup (fun i=>depth (f i)))+1
  | .modp _ f => (Finset.univ.sup (fun i=>depth (f i)))+1
  | .table _ c => (Finset.univ.sup (fun i=>depth (c i)))+1

theorem network_degree_bound (R : Seed p r K) (hr : 0<r) (N : Network p K H α) :
    degreeBound R (max H (r*(p-1))) (depth p N) (lower (r:=r) p N) := by
  have hL : p-1≤r*(p-1) := by simpa using Nat.mul_le_mul_right (p-1) hr
  have h1 : 1≤r*(p-1) := by
    have hp := (Fact.out : p.Prime).two_le
    omega
  induction N with
  | const | input => trivial
  | neg t ih => exact ⟨(sub_degree p (X 0)).trans (by simpa using h1.trans (le_max_right H _)),fun _=>ih⟩
  | any f ih =>
    refine ⟨(wideOr_degree p R).trans (le_max_right H _),?_⟩
    intro i
    exact degreeBound_mono R (max H (r*(p-1))) _ _ _
      (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)) (ih i)
  | all f ih =>
    refine ⟨(and_degree p R).trans (le_max_right H _),?_⟩
    intro i
    exact degreeBound_mono R (max H (r*(p-1))) _ _ _
      (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)) (ih i)
  | modp a f ih =>
    refine ⟨(mod_degree (K:=K) p a).trans (hL.trans (le_max_right H _)),?_⟩
    intro i
    exact degreeBound_mono R (max H (r*(p-1))) _ _ _
      (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)) (ih i)

  | table f c ih =>
    apply smallGate_degreeBound R (max H (r*(p-1))) _ f _ (le_max_left _ _)
    intro i
    exact degreeBound_mono R _ _ _ _
      (Finset.le_sup (f:=fun j=>depth p (c j)) (Finset.mem_univ i)) (ih i)

theorem network_binary (x : α→ZMod p) (hx : ∀ i,x i=0 ∨ x i=1)
    (N : Network p K H α) :
    trueValue x (lower (r:=r) p N)=0 ∨ trueValue x (lower (r:=r) p N)=1 := by
  induction N with
  | const b => cases b <;> simp [lower,trueValue]
  | input i => exact hx i
  | neg t ih => rcases ih with h|h <;> simp [lower,trueValue,h]
  | any f ih =>
    simp only [lower,trueValue,ATG.ArbitraryFieldChecks.trueOr]
    split <;> simp
  | all f ih =>
    simp only [lower,trueValue,andTruth,ATG.ArbitraryFieldChecks.trueOr]
    split <;> simp
  | modp a f ih =>
    simp only [lower,trueValue,modTruth]
    split <;> simp
  | table f c ih => exact smallGate_true_binary f _ x

theorem network_local_error (x : α→ZMod p) (hx : ∀ i,x i=0 ∨ x i=1) (N : Network p K H α) :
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

  | table f c ih =>
    exact smallGate_localErrorBound x _ f _
      (fun i=>network_binary p x hx (c i)) ih

theorem network_error_count (x : α→ZMod p) (hx : ∀ i,x i=0 ∨ x i=1) (N : Network p K H α) :
    (by classical exact
      (Finset.univ.filter (fun R : Seed p r K=>
        eval x (approximation R (lower (r:=r) p N)) ≠ trueValue x (lower (r:=r) p N))).card)
    ≤ (Fintype.card (Seed p r K)/p^r) * internalCount (lower (r:=r) p N) :=
  by
    classical
    convert error_count x _ (lower (r:=r) p N) (network_local_error (r:=r) p x hx N) using 1
    congr 1
    ext R
    simp


theorem one_seed_network (X : Finset (α→ZMod p)) (N : Network p K H α)
    (hr : 0<r) (hx : ∀ x∈X,∀ i,x i=0 ∨ x i=1) :
    ∃ R : Seed p r K,
      (approximation R (lower (r:=r) p N)).totalDegree ≤ (max H (r*(p-1)))^(depth p N) ∧
      countWhere X (fun x=>eval x (approximation R (lower (r:=r) p N)) ≠
        trueValue x (lower (r:=r) p N)) * p^r ≤ X.card * internalCount (lower (r:=r) p N) := by
  classical
  let bad := fun x R=>eval x (approximation R (lower (r:=r) p N)) ≠ trueValue x (lower (r:=r) p N)
  let M := Fintype.card (Seed p r K)
  let q := p^r
  let G := internalCount (lower (r:=r) p N)
  obtain ⟨R,hR⟩ := choose_seed X bad (M/q*G) (fun x hm=>by
    unfold countWhere
    convert network_error_count (r:=r) p x (hx x hm) N using 1
    congr 1
    ext R
    simp [bad])
  refine ⟨R,?_,?_⟩
  · have hp := (Fact.out : p.Prime).two_le
    have h1 : 1≤r*(p-1) := by
      have h := Nat.mul_le_mul_right (p-1) hr
      omega
    exact approximation_degree _ _ _ _ (network_degree_bound p R hr N) (h1.trans (le_max_right H _))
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


#print axioms network_degree_bound
#print axioms network_binary
#print axioms network_local_error
#print axioms network_error_count
#print axioms one_seed_network
end
end ATG.GuardedHybridNetwork
