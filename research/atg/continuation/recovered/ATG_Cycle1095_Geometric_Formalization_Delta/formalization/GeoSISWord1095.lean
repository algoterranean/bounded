import GeoSISBridge1095

/-! Exact row-major positional matrix payload and readback. This closes the
standard mathematical fixed-width certificate representation, not the
native Turing-machine or bounded-arithmetic proof interpretation. -/
namespace ATG.GeoSISWord1095
open GeoSISPack1095 GeoSISLift1095 GeoSISBridge1095

def digits (B k : Nat) : Nat → List Nat
  | 0 => []
  | d+1 => k % B :: digits B (k / B) d

theorem unpack_pack (B : Nat) (hB : 0 < B) (xs : List Nat)
    (h : ∀ a ∈ xs, a<B) : digits B (pack B xs) xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ a ∈ xs, a<B := fun a ha => h a (by simp [ha])
    simp only [List.length_cons, digits, pack_head B x xs hx, pack_tail B x xs hB hx, ih ht]

theorem row_major_in_range (d i j : Nat) (hi : i<d) (hj : j<d) :
    i*d+j < d*d := by
  have h := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hi)
  change (i+1)*d ≤ d*d at h
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

def flatten (d : Nat) (W : Nat → Nat → Nat) : List Nat :=
  List.ofFn (fun k : Fin (d*d) => W (k.val/d) (k.val%d))

theorem flatten_length (d : Nat) (W : Nat → Nat → Nat) :
    (flatten d W).length=d*d := by simp [flatten]

theorem flatten_read (d i j : Nat) (W : Nat → Nat → Nat) (hi : i<d) (hj : j<d) :
    (flatten d W).getD (i*d+j) 0 = W i j := by
  have hd : 0<d := by omega
  have hk : i*d+j < (flatten d W).length := by
    rw [flatten_length]; exact row_major_in_range d i j hi hj
  rw [getD_in_range _ _ _ hk]
  unfold flatten
  rw [List.getElem_ofFn]
  have hdiv : (i*d+j)/d=i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (i*d+j)%d=j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [hdiv,hmod]

theorem flatten_bounded {q n m : Nat} {A W : Nat → Nat → Nat}
    (hW : LitPoint q n m A W) :
    ∀ a ∈ flatten (dim m) W, a < q := by
  intro a ha
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp ha
  have hd : 0<dim m := by simp [dim]
  have hk' : k<dim m*dim m := by rwa [flatten_length] at hk
  have hr : k/dim m < dim m := (Nat.div_lt_iff_lt_mul hd).2 hk'
  have hc : k%dim m < dim m := Nat.mod_lt _ hd
  rw [← he]
  unfold flatten
  rw [List.getElem_ofFn]
  exact hW.residue _ _ hr hc

def word (q m : Nat) (W : Nat → Nat → Nat) : Nat :=
  pack (2^bitlen q) (flatten (dim m) W)

theorem word_bound {q n m : Nat} {A W : Nat → Nat → Nat}
    (hq : 3≤q) (hW : LitPoint q n m A W) :
    word q m W < 2 ^ (dim m * dim m * bitlen q) := by
  unfold word
  have h := pack_lt (2^bitlen q) (flatten (dim m) W)
    (fun a ha => Nat.lt_trans (flatten_bounded hW a ha) (q_lt_base q (by omega)))
  rw [flatten_length, ← Nat.pow_mul, Nat.mul_comm (bitlen q)] at h
  exact h

def readWord (q m w i j : Nat) : Nat :=
  (digits (2^bitlen q) w (dim m*dim m)).getD (i*dim m+j) 0

theorem word_readback {q n m : Nat} {A W : Nat → Nat → Nat}
    (hq : 3≤q) (hW : LitPoint q n m A W) (i j : Nat)
    (hi : i<dim m) (hj : j<dim m) :
    readWord q m (word q m W) i j = W i j := by
  unfold readWord word
  have he := unpack_pack (2^bitlen q) (Nat.two_pow_pos _) (flatten (dim m) W)
    (fun a ha => Nat.lt_trans (flatten_bounded hW a ha) (q_lt_base q (by omega)))
  rw [flatten_length] at he
  rw [he]
  exact flatten_read _ i j W hi hj

theorem point_congr {q n m : Nat} {A W V : Nat → Nat → Nat}
    (hW : LitPoint q n m A W)
    (h : ∀ i j, i<dim m → j<dim m → V i j=W i j) :
    LitPoint q n m A V := by
  have h0 : 0<dim m := by simp [dim]
  have hz (i : Nat) (hi : i<m) : zi i<dim m := by simp [zi,dim]; omega
  have ht (i : Nat) (hi : i<m) : ti m i<dim m := by simp [ti,dim]; omega
  have hu (i : Nat) (hi : i<m) : ui m i<dim m := by simp [ui,dim]; omega
  constructor
  · rw [h _ _ h0 h0]; exact hW.chart
  · intro i j hi hj; rw [h _ _ hi hj]; exact hW.residue _ _ hi hj
  · intro i j hi hj; rw [h _ _ hi hj,h _ _ hj hi]; exact hW.symm _ _ hi hj
  · intro i j hi hj; rw [h _ _ hi hj,h _ _ hi h0,h _ _ h0 hj]; exact hW.rank _ _ hi hj
  · intro i hi; rw [h _ _ h0 (ht i hi),h _ _ (hz i hi) (hz i hi)]; exact hW.square i hi
  · intro i hi; rw [h _ _ (ht i hi) (hz i hi),h _ _ h0 (hz i hi)]; exact hW.cube i hi
  · intro r hr
    unfold weighted
    rw [sum_congr (fun i hi => congrArg (fun a=>A r i*a) (h 0 (zi i) h0 (hz i hi)))]
    exact hW.rows r hr
  · rw [sum_congr (fun i hi => h _ _ (hz i hi) (hu i hi))]
    exact hW.nonzero
  · intro i hi; rw [h _ _ h0 (hz i hi)]; exact hW.literal i hi

theorem dense_collision_word {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A)
    (php : ∃ k l, k < 2 * 2 ^ (n * bitlen q) ∧
      l < 2 * 2 ^ (n * bitlen q) ∧ k ≠ l ∧
      collisionMap q n m A k = collisionMap q n m A l) :
    ∃ w, w<2^(dim m*dim m*bitlen q) ∧ LitPoint q n m (denseA A) (readWord q m w) := by
  obtain ⟨W,hW⟩:=dense_collision_rank h php
  refine ⟨word q m W,word_bound h.1 hW,?_⟩
  exact point_congr hW (word_readback h.1 hW)

/-- Literal dense rank certificate with exact fixed-width natural code.
    No oracle, external rank finder, or supplied satisfying valuation. -/
theorem dense_rank_word_total {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A) :
    ∃ w, w<2^(dim m*dim m*bitlen q) ∧ LitPoint q n m (denseA A) (readWord q m w) := by
  obtain ⟨W,hW⟩:=dense_rank_total h
  refine ⟨word q m W,word_bound h.1 hW,?_⟩
  exact point_congr hW (word_readback h.1 hW)

/-- Bound the numeric code by the square of the dense residue input payload.
    In a legal dense representation n,m,ell are explicit positive sizes. -/
theorem dense_rank_polynomial_word {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A) :
    ∃ w, w<2^(16*(n*m*bitlen q)*(n*m*bitlen q)) ∧
      LitPoint q n m (denseA A) (readWord q m w) := by
  obtain ⟨w,hw,hW⟩:=dense_rank_word_total h
  have hm : 1≤m := by have ht := h.2.2.1; unfold mapInputWidth at ht; omega
  have he : 1≤bitlen q := by simp [bitlen]
  have hbits : dim m*dim m*bitlen q ≤16*(n*m*bitlen q)*(n*m*bitlen q) :=
    rank_payload_bound m n (bitlen q) hm h.2.1 he
  exact ⟨w, Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hbits), hW⟩

#print axioms dense_rank_polynomial_word
#print axioms dense_collision_word
#print axioms dense_rank_word_total
#print axioms word_readback
end ATG.GeoSISWord1095
