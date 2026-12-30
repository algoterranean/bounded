import Std
namespace A2253
theorem xor_shift (r z delta : Bool) : ((r ^^ delta) ^^ (z ^^ delta)) = (r ^^ z) := by
 cases r <;> cases z <;> cases delta <;> decide
theorem word_shift {B : Type} (r z delta : B → Bool) :
 (fun k => (r k ^^ delta k) ^^ (z k ^^ delta k)) = (fun k => r k ^^ z k) := by
 funext k
 exact xor_shift (r k) (z k) (delta k)
theorem splice_verifier {K Row B P : Type} (V : (B → Bool) → P → Prop)
 (r z : Row → K → B → Bool) (p : Row → K → P)
 (sel : K → Row) (delta : K → B → Bool)
 (h : ∀ j k, V (fun b => r j k b ^^ z j k b) (p j k)) :
 ∀ k, V (fun b => (r (sel k) k b ^^ delta k b) ^^ (z (sel k) k b ^^ delta k b))
      (p (sel k) k) := by
 intro k
 rw [word_shift]
 exact h (sel k) k
theorem template_index {K G Row I : Type} (group : K → G) (row : K → Row)
 (idx : Row → I) (rep : G → Row) (h : ∀ k, row k = rep (group k)) :
 ∃ v : G → I, ∀ k, v (group k) = idx (row k) := by
 refine ⟨fun g => idx (rep g), ?_⟩
 intro k
 rw [h k]
theorem paid_mul (a c n : Nat) (hc : 0 < c) (h : n ≤ a/c) : n*c ≤ a := by
 exact (Nat.le_div_iff_mul_le hc).mp h
#print axioms xor_shift
#print axioms word_shift
#print axioms splice_verifier
#print axioms template_index
#print axioms paid_mul
end A2253
