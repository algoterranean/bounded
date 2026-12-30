import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
open scoped BigOperators
namespace ATG.Cyclic2630

theorem pairwise_prod_dvd {I : Type} [DecidableEq I] (t : Finset I)
    (q : I → Nat) (d : Nat)
    (hp : ∀ i∈t, ∀ j∈t, i≠j → Nat.Coprime (q i) (q j))
    (hd : ∀ i∈t,q i ∣ d) : (∏ i ∈ t,q i) ∣ d := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.prod_right fun j hj=>hp i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun h=>hi (h ▸ hj))
    · exact hd i (Finset.mem_insert_self _ _)
    · exact ih (fun j hj k hk h=>hp j (Finset.mem_insert_of_mem hj) k
        (Finset.mem_insert_of_mem hk) h) (fun j hj=>hd j (Finset.mem_insert_of_mem hj))

def dist (a b : Nat) : Nat := max a b - min a b

theorem mod_dist_dvd (a b q : Nat) (h:a%q=b%q) : q ∣ dist a b := by
  by_cases hle:a≤b
  · rw [dist,max_eq_right hle,min_eq_left hle]
    exact (Nat.modEq_iff_dvd' hle).mp h
  · have hba:b≤a:=by omega
    rw [dist,max_eq_left hba,min_eq_right hba]
    exact (Nat.modEq_iff_dvd' hba).mp h.symm

theorem positive_dist {a b B : Nat} (ha:a<B) (hb:b<B) (hne:a≠b) :
    0<dist a b ∧ dist a b≤B-1 := by
  unfold dist
  omega

def fiber (W : Finset Nat) (a q : Nat) : Finset Nat :=
  W.filter fun b=>b%q=a%q

def neighbors (W : Finset Nat) (a q : Nat) : Finset Nat :=
  (W.erase a).filter fun b=>b%q=a%q

theorem fiber_insert (W : Finset Nat) (a q : Nat) (ha:a∈W) :
    fiber W a q = insert a (neighbors W a q) := by
  ext b
  simp only [fiber,neighbors,Finset.mem_filter,Finset.mem_insert,Finset.mem_erase]
  by_cases h:b=a
  · simp [h,ha]
  · simp [h]

theorem neighbor_budget (W : Finset Nat) (a q C : Nat) (ha:a∈W)
    (hc:0<C) (hz:C∣(fiber W a q).card) :
    C-1≤(neighbors W a q).card := by
  have he : a∉neighbors W a q := by simp [neighbors]
  rw [fiber_insert W a q ha,Finset.card_insert_of_notMem he] at hz
  exact Nat.sub_le_of_le_add (Nat.le_of_dvd (by omega) hz)

def inc (q : Nat) (a b : Nat) : Nat := if b%q=a%q then q else 1

theorem row_product (W : Finset Nat) (a q : Nat) :
    (∏ b ∈ W.erase a, inc q a b) = q^(neighbors W a q).card := by
  unfold inc neighbors
  rw [←Finset.prod_filter]
  simp

theorem col_product {I : Type} [DecidableEq I] (t : Finset I) (q : I→Nat)
    (a b B : Nat) (ha:a<B) (hb:b<B) (hne:a≠b)
    (hp : ∀ i∈t, ∀ j∈t, i≠j → Nat.Coprime (q i) (q j)) :
    (∏ j ∈ t, inc (q j) a b) ≤ B-1 := by
  have h0:=positive_dist ha hb hne
  unfold inc
  rw [←Finset.prod_filter]
  have hdiv : (∏ i ∈ t.filter (fun j=>b%q j=a%q j), q i) ∣ dist a b := by
    apply pairwise_prod_dvd
    · intro i hi j hj hij
      exact hp i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
    · intro i hi
      exact mod_dist_dvd a b (q i) (Finset.mem_filter.mp hi).2.symm
  exact (Nat.le_of_dvd h0.1 hdiv).trans h0.2

/-- Literal integer place budget; each counted incidence is one
distinct actual neighboring binary address, and pairwise-coprime
address moduli cannot divide one difference beyond its paid height. -/
theorem collision_budget {I : Type} [DecidableEq I] (t : Finset I)
    (q C : I→Nat) (W : Finset Nat) (a B : Nat) (ha:a∈W)
    (hB:∀ b∈W,b<B) (hq:∀ i∈t,1≤q i) (hc:∀ i∈t,0<C i)
    (hp:∀ i∈t,∀ j∈t,i≠j→Nat.Coprime (q i) (q j))
    (hz:∀ i∈t,C i∣(fiber W a (q i)).card) :
    (∏ i ∈ t,q i^(C i-1)) ≤ (B-1)^(W.card-1) := by
  calc
    (∏ i ∈ t,q i^(C i-1)) ≤ ∏ i ∈ t,q i^(neighbors W a (q i)).card := by
      apply Finset.prod_le_prod'
      intro i hi
      exact Nat.pow_le_pow_right (hq i hi) (neighbor_budget W a (q i) (C i) ha (hc i hi) (hz i hi))
    _ = ∏ i ∈ t, ∏ b ∈ W.erase a, inc (q i) a b := by
      apply Finset.prod_congr rfl
      intro i _
      exact (row_product W a (q i)).symm
    _ = ∏ b ∈ W.erase a, ∏ i ∈ t, inc (q i) a b := Finset.prod_comm
    _ ≤ ∏ _b ∈ W.erase a,(B-1) := by
      apply Finset.prod_le_prod'
      intro b hb
      have hb' :=Finset.mem_erase.mp hb
      exact col_product t q a b B (hB a ha) (hB b hb'.2) hb'.1.symm hp
    _ = (B-1)^(W.card-1) := by simp [Finset.card_erase_of_mem ha]

/-- When the paid product exceeds the maximum possible incidence budget,
all-zero syndrome counts cannot coexist with a genuinely sparse support. -/
theorem sparse_sound {I : Type} [DecidableEq I] (t : Finset I)
    (q C : I→Nat) (W : Finset Nat) (B s : Nat)
    (hB:∀ b∈W,b<B) (hs:W.card≤s) (hB':2≤B)
    (hq:∀ i∈t,1≤q i) (hc:∀ i∈t,0<C i)
    (hp:∀ i∈t,∀ j∈t,i≠j→Nat.Coprime (q i) (q j))
    (hz:∀ i∈t,∀ a∈W,C i∣(fiber W a (q i)).card)
    (hgap:(B-1)^(s-1)<∏ i ∈ t,q i^(C i-1)) : W=∅ := by
  by_contra h
  obtain ⟨a,ha⟩:=Finset.nonempty_iff_ne_empty.mpr h
  have hb:=collision_budget t q C W a B ha hB hq hc hp (fun i hi=>hz i hi a ha)
  have he : (B-1)^(W.card-1) ≤ (B-1)^(s-1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact (Nat.not_lt_of_ge (hb.trans he)) hgap

#print axioms pairwise_prod_dvd
#print axioms mod_dist_dvd
#print axioms positive_dist
#print axioms fiber_insert
#print axioms neighbor_budget
#print axioms row_product
#print axioms col_product
#print axioms collision_budget
#print axioms sparse_sound
end ATG.Cyclic2630
