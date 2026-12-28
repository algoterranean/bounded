import Std

/-! C1095: concrete dense modular-linear collision map, using only Lean core.
   The model here is standard Nat/List arithmetic. The bounded-arithmetic
   formal syntactic interpretation and witness-theorem application are separate. -/
namespace ATG.GeoSISPack1095

def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * pack B xs

theorem pack_lt (B : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x < B) : pack B xs < B ^ xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ a ∈ xs, a < B := fun a ha => h a (by simp [ha])
    have hp := ih hxs
    change x + B * pack B xs < B ^ (xs.length + 1)
    calc
      x + B * pack B xs < B + B * pack B xs := Nat.add_lt_add_right hx _
      _ = B * (pack B xs + 1) := by simp [Nat.mul_add, Nat.add_comm]
      _ ≤ B * B ^ xs.length := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hp)
      _ = B ^ (xs.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem pack_head (B x : Nat) (xs : List Nat) (hx : x < B) :
    pack B (x :: xs) % B = x := by
  simp [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem pack_tail (B x : Nat) (xs : List Nat) (hB : 0 < B) (hx : x < B) :
    pack B (x :: xs) / B = pack B xs := by
  simp [pack, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx]

theorem pack_inj_fixed (B : Nat) (hB : 0 < B) (xs ys : List Nat)
    (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x < B) (hy : ∀ y ∈ ys, y < B)
    (heq : pack B xs = pack B ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hxx := hx x (by simp)
      have hyy := hy y (by simp)
      have hxy : x = y := by
        rw [← pack_head B x xs hxx, ← pack_head B y ys hyy, heq]
      have ht : pack B xs = pack B ys := by
        rw [← pack_tail B x xs hB hxx, ← pack_tail B y ys hB hyy, heq]
      have hrest := ih ys (by simpa using hlen)
        (fun a ha => hx a (by simp [ha]))
        (fun a ha => hy a (by simp [ha])) ht
      simp [hxy, hrest]

def bits (k : Nat) : Nat → List Nat
  | 0 => []
  | b + 1 => k % 2 :: bits (k / 2) b

theorem bits_length (k b : Nat) : (bits k b).length = b := by
  induction b generalizing k with
  | zero => rfl
  | succ b ih => simp [bits, ih]

theorem bits_binary (k b : Nat) : ∀ a ∈ bits k b, a < 2 := by
  induction b generalizing k with
  | zero => simp [bits]
  | succ b ih =>
    intro a ha
    simp only [bits, List.mem_cons] at ha
    rcases ha with he | hr
    · subst a; exact Nat.mod_lt _ (by decide)
    · exact ih _ a hr

theorem bits_pack (k b : Nat) (hk : k < 2 ^ b) :
    pack 2 (bits k b) = k := by
  induction b generalizing k with
  | zero => simp [bits, pack]; simp at hk; omega
  | succ b ih =>
    have hdiv : k / 2 < 2 ^ b :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using hk)
    simp only [bits, pack, ih _ hdiv]
    exact Nat.mod_add_div k 2

def padded (k d m : Nat) : List Nat := bits k d ++ List.replicate (m-d) 0

theorem padded_length (k d m : Nat) (hd : d ≤ m) : (padded k d m).length = m := by
  simp [padded, bits_length, Nat.add_sub_of_le hd]

theorem padded_binary (k d m : Nat) : ∀ a ∈ padded k d m, a < 2 := by
  intro a ha
  rw [padded, List.mem_append] at ha
  rcases ha with h | h
  · exact bits_binary k d a h
  · have he := (List.mem_replicate.mp h).2
    omega

theorem padded_inj (k l d m : Nat) (hk : k < 2 ^ d) (hl : l < 2 ^ d)
    (he : padded k d m = padded l d m) : k = l := by
  unfold padded at he
  have hb := List.append_cancel_right he
  rw [← bits_pack k d hk, ← bits_pack l d hl, hb]

def bitlen (q : Nat) : Nat := q.log2 + 1

theorem q_lt_base (q : Nat) (hq : q ≠ 0) : q < 2 ^ bitlen q := by
  exact (Nat.log2_lt hq).1 (by simp [bitlen])

def dotMod (q : Nat) (row x : List Nat) : Nat :=
  ((List.zipWith (· * ·) row x).sum) % q

def image (q : Nat) (A : List (List Nat)) (x : List Nat) : List Nat :=
  A.map (fun row => dotMod q row x)

def mapInputWidth (q n : Nat) := n * bitlen q + 1

def collisionMap (q n m : Nat) (A : List (List Nat)) (k : Nat) : Nat :=
  pack (2 ^ bitlen q) (image q A (padded k (mapInputWidth q n) m))

theorem image_length (q : Nat) (A : List (List Nat)) (x : List Nat) :
    (image q A x).length = A.length := by simp [image]

theorem image_bounded (q : Nat) (hq : 0 < q) (A : List (List Nat)) (x : List Nat) :
    ∀ a ∈ image q A x, a < q := by
  intro a ha
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp ha
  exact Nat.mod_lt _ hq

theorem collision_range (q n m : Nat) (A : List (List Nat)) (k : Nat)
    (hq : 0 < q) (hn : A.length = n) :
    collisionMap q n m A k < 2 ^ (n * bitlen q) := by
  unfold collisionMap
  have h := pack_lt (2^bitlen q)
    (image q A (padded k (mapInputWidth q n) m))
    (fun a ha => Nat.lt_trans (image_bounded q hq A _ a ha) (q_lt_base q (by omega)))
  rw [image_length, hn, ← Nat.pow_mul, Nat.mul_comm (bitlen q) n] at h
  exact h

theorem collision_map_readback (q n m : Nat) (A : List (List Nat)) (k l : Nat)
    (hq : 0 < q) (hk : k < 2 ^ mapInputWidth q n) (hl : l < 2 ^ mapInputWidth q n)
    (hm : mapInputWidth q n ≤ m) (hne : k ≠ l)
    (he : collisionMap q n m A k = collisionMap q n m A l) :
    ∃ x y : List Nat, x.length = m ∧ y.length = m ∧ x ≠ y ∧
      (∀ a ∈ x, a < 2) ∧ (∀ a ∈ y, a < 2) ∧ image q A x = image q A y := by
  let d := mapInputWidth q n
  refine ⟨padded k d m, padded l d m, padded_length k d m hm, padded_length l d m hm,
    ?_, padded_binary k d m, padded_binary l d m, ?_⟩
  · intro heq; exact hne (padded_inj k l d m hk hl heq)
  · apply pack_inj_fixed (2 ^ bitlen q) (Nat.two_pow_pos _)
    · simp [image]
    · intro a ha
      exact Nat.lt_trans (image_bounded q hq A _ a ha) (q_lt_base q (by omega))
    · intro a ha
      exact Nat.lt_trans (image_bounded q hq A _ a ha) (q_lt_base q (by omega))
    · exact he

/-- The exact domain is twice the codomain. -/
theorem twice_domain (q n : Nat) :
    2 ^ mapInputWidth q n = 2 * 2 ^ (n * bitlen q) := by
  simp [mapInputWidth, Nat.pow_succ, Nat.mul_comm]

def DenseLegal (q n m : Nat) (A : List (List Nat)) : Prop :=
  3 ≤ q ∧ 1 ≤ n ∧ mapInputWidth q n ≤ m ∧ A.length = n ∧
    ∀ row ∈ A, row.length = m ∧ ∀ a ∈ row, a < q

/-- An explicit positive transfer from a collision for this exact map.
    The higher-order premise is the specified instance of iWPHP, not
    a claim that it has been formalized in a first-order PV theory. -/
theorem exact_collision_instance (q n m : Nat) (A : List (List Nat))
    (h : DenseLegal q n m A)
    (php : ∃ k l, k < 2 * 2 ^ (n * bitlen q) ∧
      l < 2 * 2 ^ (n * bitlen q) ∧ k ≠ l ∧
      collisionMap q n m A k = collisionMap q n m A l) :
    ∃ x y : List Nat, x.length = m ∧ y.length = m ∧ x ≠ y ∧
      (∀ a ∈ x, a < 2) ∧ (∀ a ∈ y, a < 2) ∧ image q A x = image q A y := by
  obtain ⟨k,l,hk,hl,hne,he⟩ := php
  rw [← twice_domain q n] at hk hl
  exact collision_map_readback q n m A k l (by have := h.1; omega)
    hk hl h.2.2.1 hne he

theorem dense_collision_range (q n m : Nat) (A : List (List Nat))
    (h : DenseLegal q n m A) (k : Nat) :
    collisionMap q n m A k < 2 ^ (n * bitlen q) :=
  collision_range q n m A k (by have := h.1; omega) h.2.2.2.1

/-- Exact polynomial residue payload lengths for dense inputs and rank matrices.
    For legal inputs ℓ ≥ 1 and n ≥ 1, (3m+1)²ℓ ≤ 16 (nmℓ)².
    This is a bit-length inequality, not a native time bound. -/
theorem rank_payload_bound (m n ell : Nat) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (he : 1 ≤ ell) :
    (3*m+1)*(3*m+1)*ell ≤ 16*(n*m*ell)*(n*m*ell) := by
  have hd : 3*m+1 ≤ 4*m := by omega
  have hme : m ≤ n*m*ell := by
    calc
      m = 1*m := by simp
      _ ≤ n*m := Nat.mul_le_mul_right m hn
      _ = (n*m)*1 := by simp
      _ ≤ (n*m)*ell := Nat.mul_le_mul_left _ he
  have hme2 : m*ell ≤ n*m*ell := by
    apply Nat.mul_le_mul_right ell
    simpa using Nat.mul_le_mul_right m hn
  calc
    (3*m+1)*(3*m+1)*ell ≤ (4*m)*(4*m)*ell :=
      Nat.mul_le_mul_right ell (Nat.mul_le_mul hd hd)
    _ = 16*m*(m*ell) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, show 4*4=16 by decide]
    _ ≤ 16*(n*m*ell)*(n*m*ell) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hme) hme2

#print axioms rank_payload_bound
#print axioms exact_collision_instance
#print axioms pack_inj_fixed
#print axioms collision_range
#print axioms collision_map_readback
#print axioms twice_domain
end ATG.GeoSISPack1095
