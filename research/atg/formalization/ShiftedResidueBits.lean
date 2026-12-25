import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Literal padding shift from zero-residue testing to every residue.
A fixed q-slot Boolean suffix with t actual ones gives a genuine input,
not a semantic change to modulus or a variable-length oracle. -/
namespace ATG.ShiftedResidueBits
open Finset BigOperators

def shift (q j : Nat) := (q-j)%q

theorem shifted_zero (q j n : Nat) (hq : 0<q) (hj : j<q) :
    (n+shift q j)%q=0 ↔ n%q=j := by
  unfold shift
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases he : j=0
  · subst j; simp
  · have h1 : 0<q-j := by omega
    have h2 : q-j<q := by omega
    rw [Nat.mod_eq_of_lt h2]
    let a := n%q+(q-j)
    have hnr := Nat.mod_lt n hq
    have ha : 0<a := by dsimp [a]; omega
    have hb : a<q+q := by dsimp [a]; omega
    change a%q=0 ↔ n%q=j
    by_cases hc : a<q
    · rw [Nat.mod_eq_of_lt hc]
      constructor
      · omega
      · intro hh
        dsimp [a] at hc
        omega
    · have hd : q≤a := by omega
      rw [Nat.mod_eq_sub_mod hd,Nat.mod_eq_of_lt (by omega : a-q<q)]
      dsimp [a]
      omega

def addBits {I : Type*} (q t : Nat) (x : I→Bool) : (I ⊕ Fin q)→Bool
  | .inl i => x i
  | .inr j => decide (j.val<t)

/-- Direct count of the added q-slot suffix bits; the suffix never depends
on the original input x. -/
theorem suffix_count (q t : Nat) (ht : t≤q) :
    (Finset.univ.filter (fun j : Fin q=>j.val<t)).card=t := by
  classical
  let e : Fin t → { j : Fin q // j.val<t } :=
    fun i=>⟨⟨i.val,lt_of_lt_of_le i.isLt ht⟩,i.isLt⟩
  have hb : Function.Bijective e := by
    constructor
    · intro i j he
      exact Fin.ext (congrArg (fun z=>z.val.val) he)
    · rintro ⟨j,hj⟩
      exact ⟨⟨j.val,hj⟩,by rfl⟩
  have hh := Fintype.card_congr (Equiv.ofBijective e hb)
  simpa [Fintype.card_subtype, Fintype.card_fin] using hh.symm


theorem padded_weight {I : Type*} [Fintype I] (q t : Nat) (x : I→Bool) (ht : t≤q) :
    (Finset.univ.filter (fun i : I ⊕ Fin q=>addBits q t x i=true)).card =
      (Finset.univ.filter (fun i : I=>x i=true)).card+t := by
  classical
  have h : (∑ i : I⊕Fin q, if addBits q t x i=true then (1:Nat) else 0) =
      (Finset.univ.filter (fun i : I⊕Fin q=>addBits q t x i=true)).card := by
    simpa using (Finset.sum_boole (R:=Nat) (fun i : I⊕Fin q=>addBits q t x i=true) Finset.univ)
  rw [←h,Fintype.sum_sum_type]
  simp only [addBits,decide_eq_true_eq]
  simp [Finset.sum_boole,suffix_count q t ht]

theorem padded_zero_iff {I : Type*} [Fintype I] (q j : Nat) (x : I→Bool)
    (hq : 0<q) (hj : j<q) :
    (Finset.univ.filter (fun i : I⊕Fin q=>addBits q (shift q j) x i=true)).card%q=0 ↔
      (Finset.univ.filter (fun i : I=>x i=true)).card%q=j := by
  have ht : shift q j≤q := Nat.le_of_lt (Nat.mod_lt _ hq)
  rw [padded_weight q (shift q j) x ht]
  exact shifted_zero q j _ hq hj

#print axioms shifted_zero
#print axioms suffix_count
#print axioms padded_weight
#print axioms padded_zero_iff
end ATG.ShiftedResidueBits
