import Std
namespace L2206

-- One-way tag projection discards every suffix, including a wrong tag;
-- a valid original witness always maps to its own valid core assignment.
theorem crop_append {T : Type} (x tag : List T) :
    (x ++ tag).take x.length = x := by
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem one_way_crop {T : Type} (core : List T → Prop)
    (x tag : List T) (h : core x) : core ((x ++ tag).take x.length) := by
  simpa [crop_append] using h

theorem projected_cross_constant {T : Type} (core : List T → Prop)
    (x s t : List T) :
    core ((x ++ s).take x.length) ↔ core ((x ++ t).take x.length) := by
  rw [crop_append,crop_append]

def xorSum {W : Type} (v : W → Bool) : List W → Bool :=
  List.foldr (fun w b => v w ^^ b) false

theorem xor_zero {W : Type} (v : W → Bool) (ls : List W)
    (h : ∀ w ∈ ls, v w = false) : xorSum v ls = false := by
  induction ls with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have hb := ih (fun w hw => h w (by simp [hw]))
    simp [xorSum,ha] at hb ⊢
    exact hb

-- Conditional on actual column-span relation, a positive row hits a
-- basis witness. This is the checked rowwise core of nonuniform advice.
theorem basis_hit {W : Type} (v : W → Bool) (basis : List W)
    (span : ∀ w, ∃ ls : List W, (∀ a ∈ ls, a ∈ basis) ∧ v w = xorSum v ls)
    (w : W) (hw : v w = true) :
    ∃ a ∈ basis, v a = true := by
  classical
  by_cases h : ∃ a ∈ basis, v a = true
  · exact h
  · have zero : ∀ a ∈ basis, v a = false := by
      intro a ha
      cases he : v a
      · rfl
      · exact False.elim (h ⟨a,ha,he⟩)
    obtain ⟨ls,hm,he⟩ := span w
    have hz := xor_zero v ls (fun a ha => zero a (hm a ha))
    rw [he,hz] at hw
    contradiction

theorem basis_cover {W : Type} (v : W → Bool) (basis : List W)
    (span : ∀ w, ∃ ls : List W, (∀ a ∈ ls, a ∈ basis) ∧ v w = xorSum v ls) :
    (∃ w, v w = true) ↔ (∃ w ∈ basis, v w = true) := by
  constructor
  · rintro ⟨w,h⟩
    exact basis_hit v basis span w h
  · rintro ⟨w,_,h⟩
    exact ⟨w,h⟩

-- Signed Leibniz expansion congruence is invariant under entrywise
-- shifts by multiples of any modulus, not merely around an identity.
def prodTerm {I : Type} (a : I → Int) : List I → Int :=
  List.foldr (fun i z => a i * z) 1

theorem prod_mod {I : Type} (p : Int) (a b : I → Int)
    (h : ∀ i, a i % p = b i % p)
    (ls : List I) : prodTerm a ls % p = prodTerm b ls % p := by
  induction ls with
  | nil => rfl
  | cons i is ih =>
    change (a i * prodTerm a is) % p = (b i * prodTerm b is) % p
    rw [Int.mul_emod,Int.mul_emod (b i),h i,ih]

def signedExpansion {I : Type} (a : I → Int) : List (Int × List I) → Int :=
  List.foldr (fun p z => p.1 * prodTerm a p.2 + z) 0

theorem expansion_mod {I : Type} (p : Int) (a b : I → Int)
    (h : ∀ i, a i % p = b i % p)
    (ls : List (Int × List I)) :
    signedExpansion a ls % p = signedExpansion b ls % p := by
  induction ls with
  | nil => rfl
  | cons t ts ih =>
    change (t.1 * prodTerm a t.2 + signedExpansion a ts) % p =
      (t.1 * prodTerm b t.2 + signedExpansion b ts) % p
    rw [Int.add_emod,Int.add_emod (t.1 * prodTerm b t.2),ih]
    have he : (t.1 * prodTerm a t.2) % p = (t.1 * prodTerm b t.2) % p := by
      rw [Int.mul_emod,Int.mul_emod t.1,prod_mod p a b h t.2]
    rw [he]

theorem shift_mod (p a z : Int) : (a+p*z) % p = a % p := by
  rw [Int.add_emod,Int.mul_emod_right]
  simp

theorem nonzero_shifted_expansion {I : Type} (p : Int) (v z : I → Int)
    (ls : List (Int × List I)) (nonzeroV : signedExpansion v ls % p ≠ 0) :
    signedExpansion (fun i => v i+p*z i) ls ≠ 0 := by
  have h := expansion_mod p (fun i => v i+p*z i) v (fun i => shift_mod p (v i) (z i)) ls
  intro he
  rw [he] at h
  simp at h
  exact nonzeroV h.symm

#print axioms crop_append
#print axioms one_way_crop
#print axioms projected_cross_constant
#print axioms xor_zero
#print axioms basis_hit
#print axioms basis_cover
#print axioms prod_mod
#print axioms expansion_mod
#print axioms shift_mod
#print axioms nonzero_shifted_expansion
end L2206
