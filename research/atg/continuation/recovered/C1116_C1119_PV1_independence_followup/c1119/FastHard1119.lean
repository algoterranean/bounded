import Lean
namespace FastHard1119
/-- A selected test scale q is certified by an exact integer inequality. -/
theorem adaptive_smallness {q n U B : Nat}
    (hBU : B ≤ U) (cert : U^q ≤ n) : B^q ≤ n :=
  Nat.le_trans (Nat.pow_le_pow_left hBU q) cert

theorem selected_index_exact {k q : Nat}
    (qle : q ≤ k) (qmax : k ≤ q) : q=k := Nat.le_antisymm qle qmax

theorem reserve_domination {q s powGap M Msmall B b : Nat}
    (hM : Msmall ≤ M) (hgap : q^(s+powGap) ≤ q^(q/2))
    (hB : B = q^(q/2)*M) (hb : b=q^s*Msmall) :
    q^powGap*b ≤ B := by
  rw [hb,hB]
  calc
    q^powGap * (q^s * Msmall) = q^(s+powGap)*Msmall := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm powGap s]
    _ ≤ q^(q/2)*M := Nat.mul_le_mul hgap hM

theorem constant_help_reserve {c a b k : Nat} (h : c ≤ k^a)
    (M : Nat) :
    c * (k^b*M) ≤ k^(a+b)*M := by
  rw [Nat.pow_add, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

theorem protected_anchor {X H W : Type} (V : X → W → Prop)
    (D : X → H → W) (len : H → Nat) (x : X) (B U c : Nat)
    (hard : ∀ h, len h ≤ U → ¬ V x (D x h)) (budget : c*B ≤ U) :
    ∀ h, len h ≤ c*B → ¬ V x (D x h) :=
  fun h hh => hard h (Nat.le_trans hh budget)

theorem polynomial_portfolio_contradiction {X H W : Type}
    (Sat : X → Prop) (V : X → W → Prop) (len : H → Nat) (U : X → Nat)
    (D : X → H → W)
    (verify : ∀ x w, V x w → Sat x)
    (cover : ∀ x, Sat x → ∃ h, len h ≤ U x ∧ V x (D x h)) :
    ∀ x, Sat x ↔ ∃ h, len h ≤ U x ∧ V x (D x h) := by
  intro x
  exact ⟨cover x,fun ⟨h,_,hv⟩ => verify x _ hv⟩

/-- A lower priority cannot claim a location reserved by a higher priority. -/
def mayPlant (r : Nat) (reserved : Nat → Nat → Prop) (loc : Nat) : Prop :=
  ∀ s, s < r → ¬reserved s loc

theorem reservation_sound {r s loc : Nat} {reserved : Nat → Nat → Prop}
    (hs : s < r) (hr : reserved s loc) : ¬mayPlant r reserved loc :=
  fun h => h s hs hr

theorem lower_override_preserves_higher {r s loc : Nat} {reserved newReserved : Nat → Nat → Prop}
    (higher : s < r) (keep : ∀ p, p < r → reserved p loc → newReserved p loc)
    (old : reserved s loc) : newReserved s loc :=
  keep s higher old

theorem modulus_count_exceeded {B n : Nat} (more : B+1 ≤ n) : B < n := by omega
theorem modulus_last_exceeded {B m : Nat} (late : m > B) : ¬m ≤ B := Nat.not_le_of_gt late

theorem stable_negative_query {a : Bool} (observed : a = false)
    (preserve : final = a) : final = false := preserve.trans observed
theorem excluded_candidate {W : Type} {z w : W} (excluded : z ≠ w) : w ≠ z :=
  Ne.symm excluded

#print axioms adaptive_smallness
#print axioms selected_index_exact
#print axioms reserve_domination
#print axioms constant_help_reserve
#print axioms protected_anchor
#print axioms polynomial_portfolio_contradiction
#print axioms reservation_sound
#print axioms lower_override_preserves_higher
#print axioms modulus_count_exceeded
#print axioms modulus_last_exceeded
#print axioms stable_negative_query
#print axioms excluded_candidate
end FastHard1119
