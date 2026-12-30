import GeoSISPack1095
import GeoSISLift1095
import GeoSISStandardTotal1095

namespace ATG.GeoSISBridge1095
open ATG.GeoSISLift1095 ATG.GeoSISPack1095

theorem sum_shift (n : Nat) (f : Nat→Nat) :
    sumN (n+1) f = f 0 + sumN n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN, ih, sumN]; omega

theorem getD_in_range {α : Type} (xs : List α) (i : Nat) (d : α) (hi : i<xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD,List.getElem?_eq_getElem hi]

theorem zip_sum_weighted (a b : List Nat) (h : a.length=b.length) :
    (List.zipWith (·*·) a b).sum =
      weighted a.length (fun i => a.getD i 0) (fun i => b.getD i 0) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [weighted,sumN]
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have hh : as.length=bs.length := by simpa using h
      simp only [List.zipWith_cons_cons,List.sum_cons,List.length_cons,weighted,sum_shift]
      rw [ih bs hh]
      simp [weighted]

def readBool (x : List Nat) (i : Nat) : Bool := decide (x.getD i 0=1)
def denseA (A : List (List Nat)) (r i : Nat) : Nat := (A.getD r []).getD i 0

theorem readBool_bit {x : List Nat} (hx : ∀ a∈x, a<2) (i : Nat) :
    bit (readBool x i) = x.getD i 0 := by
  by_cases hi : i<x.length
  · have hb := hx x[i] (List.getElem_mem hi)
    rw [readBool,getD_in_range x i 0 hi]
    have h : x[i]=0 ∨ x[i]=1 := by omega
    rcases h with h|h <;> simp [h,bit]
  · simp [readBool,List.getD,List.getElem?_eq_none (by omega : x.length≤i),bit]

theorem weighted_list (a x : List Nat) (h : a.length=x.length)
    (hx : ∀ z∈x, z<2) :
    weighted a.length (fun i => a.getD i 0) (fun i => bit (readBool x i)) =
      (List.zipWith (·*·) a x).sum := by
  rw [zip_sum_weighted a x h]
  apply sum_congr
  intro i _
  change a.getD i 0 * bit (readBool x i) = a.getD i 0 * x.getD i 0
  rw [readBool_bit hx]

theorem distinct_readBool {x y : List Nat} {m : Nat} (hlx : x.length=m) (hly : y.length=m)
    (hx : ∀ a∈x, a<2) (hy : ∀ a∈y, a<2) (hne : x≠y) :
    ∃ j, j<m ∧ readBool x j ≠ readBool y j := by
  classical
  by_cases hd : ∃ j, j<m ∧ readBool x j≠readBool y j
  · exact hd
  · apply False.elim
    apply hne
    apply List.ext_getElem (hlx.trans hly.symm)
    intro i hi hj
    have he : readBool x i = readBool y i := by
      by_cases h : readBool x i = readBool y i
      · exact h
      · exact False.elim (hd ⟨i,by omega,h⟩)
    have hb := congrArg bit he
    rw [readBool_bit hx,readBool_bit hy,getD_in_range x i 0 hi,getD_in_range y i 0 hj] at hb
    exact hb

theorem dense_image_row {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A) {x : List Nat} (hl : x.length=m)
    (hx : ∀ a∈x, a<2) {r : Nat} (hr : r<n) :
    (image q A x).getD r 0 =
      weighted m (denseA A r) (fun i => bit (readBool x i)) % q := by
  have hrA : r<A.length := by rw [h.2.2.2.1]; exact hr
  have hlen : A[r].length=m := (h.2.2.2.2 A[r] (List.getElem_mem hrA)).1
  have hget : A.getD r [] = A[r] := getD_in_range A r [] hrA
  unfold image
  simp [List.getD,List.getElem?_map,List.getElem?_eq_getElem hrA,dotMod]
  unfold denseA
  rw [hget,←hlen,weighted_list A[r] x (hlen.trans hl.symm) hx]

theorem dense_collision_rank {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A)
    (php : ∃ k l, k < 2 * 2 ^ (n * bitlen q) ∧
      l < 2 * 2 ^ (n * bitlen q) ∧ k ≠ l ∧
      collisionMap q n m A k = collisionMap q n m A l) :
    ∃ W, LitPoint q n m (denseA A) W := by
  obtain ⟨x,y,hx,hy,hne,hbx,hby,him⟩ := exact_collision_instance q n m A h php
  obtain ⟨j,hjm,hj⟩ := distinct_readBool hx hy hbx hby hne
  refine ⟨liftW q m j (readBool x) (readBool y),lift h.1 hjm (denseA A)
    (readBool x) (readBool y) hj ?_⟩
  intro r hr
  rw [←dense_image_row h hx hbx hr,←dense_image_row h hy hby hr,him]

theorem dense_rank_total {q n m : Nat} {A : List (List Nat)}
    (h : DenseLegal q n m A) : ∃ W, LitPoint q n m (denseA A) W :=
  dense_collision_rank h (packed_collision_exists q n m A h)

#print axioms dense_collision_rank
#print axioms dense_rank_total
end ATG.GeoSISBridge1095
