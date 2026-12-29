import Std
namespace A2301
open Lean.Grind

-- A row signature is a vector in R^s; after a common-column-module
-- spanning selection, all row signatures inherit the same coefficients.
variable {R W : Type} [CommRing R] {s : Nat}

def mix (v : W → Fin s → R) : List (R × W) → Fin s → R
  | [], _ => 0
  | (c,w)::cs, i => c * v w i + mix v cs i

theorem mix_closed (v : W → Fin s → R) (M : (Fin s → R) → Prop)
    (hzero : M (fun _ => 0))
    (hadd : ∀ a b, M a → M b → M (fun i => a i+b i))
    (hscale : ∀ c a, M a → M (fun i => c*a i))
    (cs : List (R × W)) (h : ∀ t ∈ cs, M (v t.2)) : M (mix v cs) := by
  induction cs with
  | nil => exact hzero
  | cons cw cs ih =>
    obtain ⟨c,w⟩ := cw
    have hw : M (v w) := h (c,w) (by simp)
    have ht : M (mix v cs) := ih (fun t ht => h t (by simp [ht]))
    exact hadd _ _ (hscale c _ hw) ht

theorem outside_hit (v : W → Fin s → R) (M : (Fin s → R) → Prop)
    (hzero : M (fun _ => 0))
    (hadd : ∀ a b, M a → M b → M (fun i => a i+b i))
    (hscale : ∀ c a, M a → M (fun i => c*a i))
    (S : List W) (w : W) (cs : List (R × W))
    (hs : ∀ t ∈ cs, t.2 ∈ S)
    (he : v w = mix v cs) (hg : ¬ M (v w)) :
    ∃ x ∈ S, ¬ M (v x) := by
  classical
  by_cases h : ∃ x ∈ S, ¬ M (v x)
  · exact h
  · exfalso
    apply hg
    rw [he]
    apply mix_closed v M hzero hadd hscale
    intro t ht
    by_cases hm : M (v t.2)
    · exact hm
    · exact False.elim (h ⟨t.2, hs t ht, hm⟩)

omit [CommRing R] in
theorem cover_or_outlier (v : W → Fin s → R) (M : (Fin s → R) → Prop)
    (Good : W → Prop) (S : List W)
    (outside : ∃ x ∈ S, ¬ M (v x)) :
    (∃ x ∈ S, Good x) ∨ (∃ x ∈ S, ¬ Good x ∧ ¬ M (v x)) := by
  classical
  obtain ⟨x,hx,h⟩ := outside
  by_cases g : Good x
  · exact Or.inl ⟨x,hx,g⟩
  · exact Or.inr ⟨x,hx,g,h⟩

-- The dyadic joint signature has two nonzero coordinates individually.
-- Its row-local linear combination gives exactly the required bit match.
theorem dyadic_nonzero (b : Bool) :
    (1 + 2*b.toNat) % 4 ≠ 0 := by cases b <;> decide
theorem dyadic_sep (expected bit : Bool) :
    ((1+2*bit.toNat)+(4-(1+2*(!expected).toNat))) % 4 =
     if expected=bit then 2 else 0 := by cases expected <;> cases bit <;> decide

theorem budget (q found : Nat) (h : found ≥ q+1) : ¬ found ≤ q := by omega
def radixProj (c : Int) : List Int → Int
  | [] => 1
  | a::as => (a-c)*radixProj c as

theorem radixProj_root (c : Int) (xs : List Int) (h : c ∈ xs) :
    radixProj c xs = 0 := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with h | h
    · simp [radixProj,h]
    · simp [radixProj,ih h]

theorem radixProj_zero (xs : List Int) :
    radixProj 0 xs = xs.foldr (· * ·) 1 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [radixProj,ih]

#print axioms mix_closed
#print axioms outside_hit
#print axioms cover_or_outlier
#print axioms dyadic_nonzero
#print axioms dyadic_sep
#print axioms budget
#print axioms radixProj_root
#print axioms radixProj_zero
end A2301
