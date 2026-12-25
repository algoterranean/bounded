import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Finite shift-menu lemma from Paper III Rev941, Lemma partial.
Exact group orbit counting and a deterministic greedy existence proof,
with no assumed success independence. This is the combinatorial
amplification component, not the entire mixed-hull theorem. -/
namespace ATG.GuardedOrbitCover
open Finset BigOperators
noncomputable section
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def hit (U S : Finset G) (g : G) : Finset G := U.filter (fun x=>x+g∈S)
def miss (U S : Finset G) (g : G) : Finset G := U.filter (fun x=>x+g∉S)

theorem shift_column_card (S : Finset G) (x : G) :
    ((Finset.univ : Finset G).filter (fun g=>x+g∈S)).card=S.card := by
  apply Finset.card_nbij' (fun g=>x+g) (fun y=>y-x)
  · intro g hg
    exact (Finset.mem_filter.mp hg).2
  · intro y hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hy
  · intro g hg
    simp [sub_eq_add_neg,add_assoc]
  · intro y hy
    simp [sub_eq_add_neg]

theorem total_hits (U S : Finset G) :
    ∑ g : G,(hit U S g).card=U.card*S.card := by
  simp only [hit,Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ x∈U,∑ g : G, if x+g∈S then 1 else 0) =
        ∑ _x∈U,S.card := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [←Finset.card_filter,shift_column_card]
    _ = _ := by simp

/-- For density at least 1/B, there is one shift hitting at least
    1/B of any remaining subset. -/
theorem one_shift (U S : Finset G) (B : Nat)
    (hdensity : Fintype.card G≤B*S.card) :
    ∃ g : G,U.card≤B*(hit U S g).card := by
  by_contra! h
  have hlt : (∑ g : G,B*(hit U S g).card)<∑ _g : G,U.card := by
    apply Finset.sum_lt_sum
    · intro g hg
      exact (h g).le
    · exact ⟨0,Finset.mem_univ _,h 0⟩
  rw [←Finset.mul_sum,total_hits] at hlt
  have hR : (∑ _g : G,U.card)=Fintype.card G*U.card := by simp
  rw [hR] at hlt
  have hle := Nat.mul_le_mul_right U.card hdensity
  have heq : B*(U.card*S.card)=B*S.card*U.card := by ac_rfl
  rw [heq] at hlt
  omega

omit [Fintype G] in
theorem hit_miss_card (U S : Finset G) (g : G) :
    (hit U S g).card+(miss U S g).card=U.card := by
  unfold hit miss
  exact Finset.filter_card_add_filter_neg_card_eq_card _

def survivors (U S : Finset G) (z : List G) : Finset G :=
  U.filter (fun x=>∀ g∈z,x+g∉S)

theorem survivors_cons (U S : Finset G) (g : G) (z : List G) :
    survivors U S (g::z)=survivors (miss U S g) S z := by
  ext x
  simp [survivors,miss,and_assoc]

theorem survivors_subset (U S : Finset G) (z : List G) :
    survivors U S z⊆U := Finset.filter_subset _ _

/-- k greedy shifts reduce the residual cardinal with the explicit
potential B*U >= (B+k)*V. -/
theorem greedy_bound (U S : Finset G) (B : Nat)
    (hdensity : Fintype.card G≤B*S.card) (k : Nat) :
    ∃ z : List G,z.length=k ∧ (B+k)*(survivors U S z).card≤B*U.card := by
  induction k generalizing U with
  | zero => exact ⟨[],rfl,by simp [survivors]⟩
  | succ k ih =>
    obtain ⟨g,hg⟩ := one_shift U S B hdensity
    obtain ⟨z,hz,hbound⟩ := ih (miss U S g)
    refine ⟨g::z,by simp [hz],?_⟩
    rw [survivors_cons]
    have hs := Finset.card_le_card (survivors_subset (miss U S g) S z)
    have hm := Finset.card_le_card (Finset.filter_subset (fun x=>x+g∉S) U)
    have hs' : (survivors (miss U S g) S z).card≤U.card := hs.trans hm
    have hsplit := hit_miss_card U S g
    have hsplit' : B*(hit U S g).card+B*(miss U S g).card=B*U.card := by
      rw [←Nat.mul_add,hsplit]
    have hh : (survivors (miss U S g) S z).card≤B*(hit U S g).card := hs'.trans hg
    rw [show B+k.succ=(B+k)+1 by omega,Nat.add_mul,one_mul]
    omega

theorem halve (U S : Finset G) (B : Nat) (hB : 0<B)
    (hdensity : Fintype.card G≤B*S.card) :
    ∃ z : List G,z.length=B ∧ 2*(survivors U S z).card≤U.card := by
  obtain ⟨z,hz,h⟩ := greedy_bound U S B hdensity B
  refine ⟨z,hz,?_⟩
  have hh : B*(2*(survivors U S z).card)≤B*U.card := by
    rw [←Nat.mul_assoc, Nat.mul_comm B 2, two_mul]
    exact h
  exact Nat.le_of_mul_le_mul_left hh hB

theorem survivors_append (U S : Finset G) (u v : List G) :
    survivors U S (u++v)=survivors (survivors U S u) S v := by
  ext x
  simp only [survivors,Finset.mem_filter,List.mem_append,and_assoc]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx,fun g hg=>h g (Or.inl hg),fun g hg=>h g (Or.inr hg)⟩
  · rintro ⟨hx,hu,hv⟩
    exact ⟨hx,fun g hg=>hg.elim (hu g) (hv g)⟩

theorem repeated_halving (U S : Finset G) (B : Nat) (hB : 0<B)
    (hdensity : Fintype.card G≤B*S.card) (k : Nat) :
    ∃ z : List G,z.length=B*k ∧ 2^k*(survivors U S z).card≤U.card := by
  induction k generalizing U with
  | zero => exact ⟨[],rfl,by simp [survivors]⟩
  | succ k ih =>
    obtain ⟨u,hu,hh⟩ := halve U S B hB hdensity
    obtain ⟨v,hv,hbound⟩ := ih (survivors U S u)
    refine ⟨u++v,by simp [hu,hv,Nat.mul_succ,Nat.add_comm],?_⟩
    rw [survivors_append,Nat.pow_succ]
    have hh' := Nat.mul_le_mul_left 2 hbound
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh'.trans hh

theorem shift_cover (S : Finset G) (B k : Nat) (hB : 0<B)
    (hdensity : Fintype.card G≤B*S.card) (hsize : Fintype.card G<2^k) :
    ∃ z : List G,z.length=B*k ∧ ∀ x : G,∃ g∈z,x+g∈S := by
  obtain ⟨z,hz,hbound⟩ := repeated_halving (Finset.univ : Finset G) S B hB hdensity k
  refine ⟨z,hz,?_⟩
  intro x
  by_contra! h
  have hx : x∈survivors (Finset.univ : Finset G) S z := by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hpos : 1≤(survivors (Finset.univ : Finset G) S z).card :=
    Finset.card_pos.mpr ⟨x,hx⟩
  have hh := Nat.mul_le_mul_left (2^k) hpos
  simp only [Nat.mul_one] at hh
  rw [Finset.card_univ] at hbound
  exact (Nat.not_le_of_gt hsize) (hh.trans hbound)

/-- The actual group inputs in the manuscript are q-ary vectors.
For any fixed reciprocal density B, no more than B*(N*q+1) hardwired
shifts suffice, polynomial in the exposed input length. -/
theorem qary_shift_cover (q N B : Nat) [NeZero q]
    (S : Finset (Fin N→ZMod q)) (hB : 0<B)
    (hdensity : Fintype.card (Fin N→ZMod q)≤B*S.card) :
    ∃ z : List (Fin N→ZMod q),z.length=B*(N*q+1) ∧
      ∀ x : Fin N→ZMod q,∃ g∈z,x+g∈S := by
  apply shift_cover S B (N*q+1) hB hdensity
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have hpow : ∀ q : Nat,q≤2^q := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.pow_succ]
      have hp : 0<2^t := by positivity
      omega
  have hh := Nat.pow_le_pow_left (hpow q) N
  rw [←Nat.pow_mul, Nat.mul_comm q N] at hh
  exact hh.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))

theorem qary_sum_correction (q N : Nat) (x g : Fin N→ZMod q) :
    (∑ i : Fin N,(x i+g i))-(∑ i : Fin N,g i)=∑ i : Fin N,x i := by
  rw [Finset.sum_add_distrib,add_sub_cancel_right]

#print axioms shift_column_card
#print axioms total_hits
#print axioms one_shift
#print axioms hit_miss_card
#print axioms survivors_cons
#print axioms survivors_subset
#print axioms greedy_bound
#print axioms halve
#print axioms survivors_append
#print axioms repeated_halving
#print axioms shift_cover
#print axioms qary_shift_cover
#print axioms qary_sum_correction
end
end ATG.GuardedOrbitCover
