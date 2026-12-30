import Std
namespace ROOT2255
theorem good_implies_active {α : Type} (active extracted : α → Prop)
    (x : α) (h : active x ∧ extracted x) : active x := h.1
theorem activity_equality {α : Type} (active extracted : α → Prop)
    (cover : ∀ x,active x → extracted x) (x : α) :
    (active x ∧ extracted x) ↔ active x :=
  ⟨And.left, fun h => ⟨h,cover x h⟩⟩
theorem verified_preimage {S R P : Type} (G : S → R × P)
    (Accept : R → P → Prop) (good : S → Prop)
    (valid : ∀ s,good s → Accept (G s).1 (G s).2)
    (s : S) (r : R) (h : good s) (e : (G s).1=r) :
    ∃ p,Accept r p := ⟨(G s).2, by rw [←e]; exact valid s h⟩
-- On total seeds T, A active and M total inversion failures, inverse-poly
-- activity and a paid stronger total error imply small active failure.
theorem failure_scale (T A M B q : Nat)
    (hA : T ≤ q*A) (hM : 20*q*M ≤ T) (hB : B ≤ M)
    (hq : 0<q) : 20*B ≤ A := by
  have hm : 20*q*B ≤ 20*q*M := Nat.mul_le_mul_left _ hB
  have h : q*(20*B) ≤ q*A := by
    calc
      q*(20*B) = 20*q*B := by rw [Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ 20*q*M := hm
      _ ≤ T := hM
      _ ≤ q*A := hA
  exact Nat.le_of_mul_le_mul_left h hq
theorem tv_paid_bound (T good invertBad freshLoss : Nat)
    (h : T ≤ good+invertBad+freshLoss)
    (h1 : 20*invertBad≤T) (h2 : 10*freshLoss≤T) : 17*T≤20*good := by omega
theorem length_alignment_counter (n : Nat) : ¬ (n%2=0 ∧ n%2=1) := by omega
theorem accepted_first {α : Type} (xs : List α) (ok : α → Prop)
    (x : α) (h : x ∈ xs ∧ ok x) : ∃ y ∈ xs,ok y := ⟨x,h.1,h.2⟩
#print axioms good_implies_active
#print axioms activity_equality
#print axioms verified_preimage
#print axioms failure_scale
#print axioms tv_paid_bound
#print axioms length_alignment_counter
#print axioms accepted_first
end ROOT2255
