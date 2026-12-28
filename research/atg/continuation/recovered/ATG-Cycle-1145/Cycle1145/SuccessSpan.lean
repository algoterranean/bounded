import Std
namespace Cycle1145

/-- Ordered suffix evaluation, from right to left. -/
def run {V : Type} (A : Nat → Bool → V → V) (j : Nat) (xs : List Bool) (v : V) : V :=
  match xs with
  | [] => v
  | b :: bs => A j b (run A (j+1) bs v)

/-- Local coordinate commutation suffices for global reconstruction.
No semantic assumption about the span of all histories is required. -/
theorem reconstruct {V C : Type} (A : Nat → Bool → V → V)
    (L : Nat → Bool → C → C) (D : Nat → C → V)
    (localEq : ∀ j b c, D j (L j b c) = A j b (D (j+1) c))
    (j : Nat) (xs : List Bool) (c : C) :
    D j (run L j xs c) = run A j xs (D (j+xs.length) c) := by
  induction xs generalizing j with
  | nil => simp [run]
  | cons b bs ih =>
    simp only [run, localEq, List.length_cons]
    rw [ih]
    congr 1
    have he : j + 1 + bs.length = j + (bs.length + 1) := by omega
    rw [he]

def combine (terms : List (Bool × Bool)) : Bool :=
  match terms with
  | [] => false
  | (a,b) :: bs => (a && b) ^^ combine bs

theorem combine_zero (terms : List (Bool × Bool))
    (h : ∀ z ∈ terms, z.2 = false) : combine terms = false := by
  induction terms with
  | nil => rfl
  | cons z zs ih =>
    have hz := h z (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp [combine, hz, hr]

/-- For a fixed row, a nonzero entry requires a nonzero basis entry. -/
theorem nonzero_pivot (terms : List (Bool × Bool)) (h : combine terms = true) :
    ∃ z ∈ terms, z.2 = true := by
  classical
  by_cases hp : ∃ z ∈ terms, z.2 = true
  · exact hp
  · have hz : ∀ z ∈ terms, z.2 = false := by
      intro z hz
      cases he : z.2
      · rfl
      · exact False.elim (hp ⟨z, hz, he⟩)
    rw [combine_zero terms hz] at h
    contradiction

theorem row_span_vanishes {F Y : Type} (G : F → Y → Bool)
    (pivots : List Y) (f : F) (coeff : Y → Y → Bool)
    (recon : ∀ y, G f y = combine (pivots.map (fun p => (coeff y p, G f p))))
    (hz : ∀ p ∈ pivots, G f p = false) : ∀ y, G f y = false := by
  intro y
  rw [recon]
  apply combine_zero
  intro z hz'
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz'
  exact hz p hp

theorem diagonal_span_refutes {F Y : Type} (V G : F → Y → Bool)
    (pivots : List Y) (f : F) (coeff : Y → Y → Bool)
    (recon : ∀ y, G f y = combine (pivots.map (fun p => (coeff y p, G f p))))
    (diagonal : ∀ y, V f y = true → G f y = true)
    (hz : ∀ p ∈ pivots, G f p = false) :
    ∀ y, V f y = false := by
  intro y
  have hg := row_span_vanishes G pivots f coeff recon hz y
  cases hv : V f y
  · rfl
  · have h := diagonal y hv
    rw [hg] at h
    contradiction

theorem row_span_hit {F Y : Type} (G : F → Y → Bool)
    (pivots : List Y) (f : F) (coeff : Y → Y → Bool)
    (recon : ∀ y, G f y = combine (pivots.map (fun p => (coeff y p, G f p))))
    (hy : ∃ y, G f y = true) : ∃ p ∈ pivots, G f p = true := by
  obtain ⟨y,hy⟩ := hy
  rw [recon] at hy
  obtain ⟨z,hz,hv⟩ := nonzero_pivot _ hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact ⟨p,hp,hv⟩

theorem covered_search_hit {F Y : Type} (V G : F → Y → Bool)
    (pivots : List Y) (f : F) (coeff : Y → Y → Bool)
    (recon : ∀ y, G f y = combine (pivots.map (fun p => (coeff y p, G f p))))
    (diagonal : ∀ y, V f y = true → G f y = true)
    (sound : ∀ y, G f y = true → ∃ z, V f z = true) :
    (∃ p ∈ pivots, G f p = true) ↔ ∃ y, V f y = true := by
  constructor
  · rintro ⟨p, _, hp⟩; exact sound p hp
  · rintro ⟨y, hy⟩; exact row_span_hit G pivots f coeff recon ⟨y, diagonal y hy⟩

def tuples {A : Type} : List (List A) → List (List A)
  | [] => [[]]
  | a :: as => a.flatMap (fun x => (tuples as).map (List.cons x))

theorem flatMap_const_length {A B : Type} (a : List A) (f : A → List B)
    (m : Nat) (h : ∀ x ∈ a, (f x).length = m) :
    (a.flatMap f).length = a.length * m := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.add_mul, Nat.add_comm]

def lengthsProd {A : Type} : List (List A) → Nat
  | [] => 1
  | x :: xs => x.length * lengthsProd xs

theorem tuples_length {A : Type} (a : List (List A)) :
    (tuples a).length = lengthsProd a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [tuples, lengthsProd]
    rw [flatMap_const_length x _ (tuples xs).length]
    · rw [ih]
    · intro y hy
      simp

#print axioms flatMap_const_length
#print axioms tuples_length
#print axioms reconstruct
#print axioms combine_zero
#print axioms nonzero_pivot
#print axioms row_span_vanishes
#print axioms diagonal_span_refutes
#print axioms row_span_hit
#print axioms covered_search_hit
end Cycle1145
