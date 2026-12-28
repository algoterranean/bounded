import GeoSISWord1095
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace ATG.GeoSISPrime1096
open ATG.GeoSISLift1095 ATG.GeoSISPack1095 ATG.GeoSISBridge1095 ATG.GeoSISWord1095

theorem natCast_inj_small {q a b : Nat} (ha : a<q) (hb : b<q)
    (h : (a:ZMod q)=(b:ZMod q)) : a=b := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at hv
  exact hv

theorem cast_minus_one {q : Nat} (hq : 3≤q) :
    ((q-1:Nat):ZMod q)=(-1:ZMod q) := by
  have hs := congrArg (fun n : Nat => (n:ZMod q)) (show q-1+1=q by omega)
  change ((q-1+1:Nat):ZMod q)=(q:ZMod q) at hs
  rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at hs
  calc
    _ = ((q-1:Nat):ZMod q)+1-1 := by ring
    _ = -1 := by rw [hs,zero_sub]

theorem cube_root_ternary {q a : Nat} (hq : 3≤q) (hp : Nat.Prime q)
    (ha : a<q) (hc : ((a*a)%q)*a%q=a) :
    a=0 ∨ a=1 ∨ a=q-1 := by
  letI : Fact q.Prime := ⟨hp⟩
  have hcast := congrArg (fun n : Nat => (n:ZMod q)) hc
  change ((((a*a)%q)*a%q:Nat):ZMod q)=(a:ZMod q) at hcast
  rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul] at hcast
  let z : ZMod q := a
  have hz : z*z*z=z := hcast
  have hf : z*(z-1)*(z+1)=0 := by
    calc
      _ = z*z*z-z := by ring
      _ = 0 := by rw [hz,sub_self]
  rcases mul_eq_zero.mp hf with h|h
  · rcases mul_eq_zero.mp h with hzero|hone
    · left
      exact natCast_inj_small ha (by omega : 0<q) (by simpa [z] using hzero)
    · right; left
      exact natCast_inj_small ha (by omega : 1<q) (by simpa [z] using sub_eq_zero.mp hone)
  · right; right
    have hn : z = -1 := by
      calc
        _ = z+1-1 := by ring
        _ = -1 := by rw [h,zero_sub]
    exact natCast_inj_small ha (by omega : q-1<q) (by
      rw [cast_minus_one hq]
      exact hn)

/-! Pure witness: exactly the previously checked polynomial equations, with
explicit ternary readback condition omitted. Canonical residue checking
is part of the finite word representation, not an extra field equation. -/
structure PurePoint (q n m : Nat) (A W : Nat→Nat→Nat) : Prop where
  chart : W 0 0 = 1
  residue : ∀ i j, i<dim m → j<dim m → W i j<q
  symm : ∀ i j, i<dim m → j<dim m → W i j=W j i
  rank : ∀ i j, i<dim m → j<dim m → W i j=(W i 0*W 0 j)%q
  square : ∀ i, i<m → W 0 (ti m i)=W (zi i) (zi i)
  cube : ∀ i, i<m → W (ti m i) (zi i)=W 0 (zi i)
  rows : ∀ r, r<n → weighted m (A r) (fun i => W 0 (zi i)) % q = 0
  nonzero : sumN m (fun i => W (zi i) (ui m i)) % q = 1

theorem literal_to_pure {q n m : Nat} {A W : Nat→Nat→Nat}
    (h : LitPoint q n m A W) : PurePoint q n m A W :=
  ⟨h.chart,h.residue,h.symm,h.rank,h.square,h.cube,h.rows,h.nonzero⟩

theorem pure_cube_residue {q n m : Nat} {A W : Nat→Nat→Nat}
    (h : PurePoint q n m A W) {i : Nat} (hi : i<m) :
    ((W 0 (zi i)*W 0 (zi i))%q)*W 0 (zi i)%q=W 0 (zi i) := by
  have h0 : 0<dim m := by simp [dim]
  have hz : zi i<dim m := by simp [zi,dim]; omega
  have ht : ti m i<dim m := by simp [ti,dim]; omega
  have htval : W 0 (ti m i) = W 0 (zi i)*W 0 (zi i)%q := by
    rw [h.square i hi,h.rank (zi i) (zi i) hz hz,h.symm (zi i) 0 hz h0]
  calc
    _ = (W 0 (ti m i)*W 0 (zi i))%q := by rw [htval]
    _ = (W (ti m i) 0*W 0 (zi i))%q := by rw [h.symm (ti m i) 0 ht h0]
    _ = W (ti m i) (zi i) := (h.rank (ti m i) (zi i) ht hz).symm
    _ = W 0 (zi i) := h.cube i hi

theorem pure_to_literal_prime {q n m : Nat} (hq : 3≤q) (hp : Nat.Prime q)
    {A W : Nat→Nat→Nat} (h : PurePoint q n m A W) : LitPoint q n m A W := by
  refine ⟨h.chart,h.residue,h.symm,h.rank,h.square,h.cube,h.rows,h.nonzero,?_⟩
  intro i hi
  exact cube_root_ternary hq hp (h.residue 0 (zi i) (by simp [dim]) (by simp [dim,zi]; omega))
    (pure_cube_residue h hi)

theorem pure_iff_literal_prime {q n m : Nat} (hq : 3≤q) (hp : Nat.Prime q)
    (A W : Nat→Nat→Nat) : PurePoint q n m A W ↔ LitPoint q n m A W :=
  ⟨pure_to_literal_prime hq hp,literal_to_pure⟩

theorem pure_rank_iff_collision_prime {q n m : Nat} (hq : 3≤q) (hp : Nat.Prime q)
    (A : Nat→Nat→Nat) :
    (∃ W, PurePoint q n m A W) ↔
      ∃ x y : Nat→Bool, (∃ j, j<m ∧ x j ≠ y j) ∧
        (∀ r, r<n → weighted m (A r) (fun i => bit (x i)) % q =
          weighted m (A r) (fun i => bit (y i)) % q) := by
  constructor
  · rintro ⟨W,hW⟩
    exact (literal_rank_iff_collision hq A).1 ⟨W,pure_to_literal_prime hq hp hW⟩
  · intro h
    obtain ⟨W,hW⟩ := (literal_rank_iff_collision hq A).2 h
    exact ⟨W,literal_to_pure hW⟩

theorem dense_pure_collision_word {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A)
    (php : ∃ k l, k < 2 * 2 ^ (n * bitlen q) ∧
      l < 2 * 2 ^ (n * bitlen q) ∧ k ≠ l ∧
      collisionMap q n m A k = collisionMap q n m A l) :
    ∃ w, w<2^(dim m*dim m*bitlen q) ∧ PurePoint q n m (denseA A) (readWord q m w) := by
  obtain ⟨w,hw,hW⟩ := dense_collision_word h php
  exact ⟨w,hw,literal_to_pure hW⟩

theorem dense_pure_rank_word_total {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A) :
    ∃ w, w<2^(dim m*dim m*bitlen q) ∧ PurePoint q n m (denseA A) (readWord q m w) := by
  obtain ⟨w,hw,hW⟩ := dense_rank_word_total h
  exact ⟨w,hw,literal_to_pure hW⟩

theorem dense_pure_rank_polynomial_word {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A) :
    ∃ w, w<2^(16*(n*m*bitlen q)*(n*m*bitlen q)) ∧
      PurePoint q n m (denseA A) (readWord q m w) := by
  obtain ⟨w,hw,hW⟩ := dense_rank_polynomial_word h
  exact ⟨w,hw,literal_to_pure hW⟩

theorem pure_word_readback_prime {q n m w : Nat} (hq : 3≤q) (hp : Nat.Prime q)
    {A : Nat→Nat→Nat} (h : PurePoint q n m A (readWord q m w)) :
    (∃ i, i<m ∧ xProj q (readWord q m w) i ≠ yProj q (readWord q m w) i) ∧
    (∀ r, r<n → weighted m (A r) (fun i => bit (xProj q (readWord q m w) i)) % q =
      weighted m (A r) (fun i => bit (yProj q (readWord q m w) i)) % q) :=
  project hq (pure_to_literal_prime hq hp h)

theorem pure_word_ternary_prime {q n m w : Nat} (hq : 3≤q) (hp : Nat.Prime q)
    {A : Nat→Nat→Nat} (h : PurePoint q n m A (readWord q m w)) :
    ∀ i, i<m → readWord q m w 0 (zi i)=0 ∨ readWord q m w 0 (zi i)=1 ∨ readWord q m w 0 (zi i)=q-1 :=
  (pure_to_literal_prime hq hp h).literal

/-- The primality hypothesis cannot be deleted: the pure cubic admits
 the extra residue 3 modulo 8. This is a full five-variable rank point. -/
def compositeVec : Nat→Nat :=
  pointVec 5 (fun i => if i=0 then 3 else 0)
    (fun i => if i=0 then 1 else 0) (fun i => if i=0 then 3 else 0)
def compositeRank : Nat→Nat→Nat := mkW 8 compositeVec
theorem composite_pure_not_literal :
    PurePoint 8 1 5 (fun _ _ => 0) compositeRank ∧
      ¬LitPoint 8 1 5 (fun _ _ => 0) compositeRank := by
  constructor
  · constructor
    · decide
    · intro i j _ _
      exact Nat.mod_lt _ (by decide)
    · intro i j _ _
      simp [compositeRank,mkW,Nat.mul_comm]
    · intro i j _ _
      have h0 : compositeVec 0=1 := by decide
      simp only [compositeRank,mkW,h0,Nat.one_mul,Nat.mul_one]
      exact Nat.mul_mod _ _ _
    · intro i hi
      interval_cases i <;> decide
    · intro i hi
      interval_cases i <;> decide
    · intro r hr
      interval_cases r <;> decide
    · decide
  · intro h
    have ht := h.literal 0 (by decide)
    have hc : compositeRank 0 (zi 0)=3 := by decide
    rw [hc] at ht
    omega
#print axioms composite_pure_not_literal
#print axioms cube_root_ternary
#print axioms pure_iff_literal_prime
#print axioms pure_rank_iff_collision_prime
#print axioms dense_pure_rank_polynomial_word
#print axioms pure_word_readback_prime
end ATG.GeoSISPrime1096
