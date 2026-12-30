import PaperII
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
namespace G3068
open ATG.PaperII

theorem infinite_residue (S : Nat → Prop) (L : Nat) (hL : 0 < L)
    (hS : InfiniteOn S) :
    ∃ a < L, InfiniteOn (fun m => S m ∧ m % L = a) := by
  classical
  by_contra hn
  push_neg at hn
  have hb : ∀ a : Fin L, ∃ n, ∀ m, n < m → ¬ (S m ∧ m % L = a.val) := by
    intro a
    have h := hn a.val a.isLt
    unfold InfiniteOn at h
    push_neg at h
    exact h
  choose b hb using hb
  let N := Finset.univ.sup b
  obtain ⟨m, hm, hs⟩ := hS N
  let a : Fin L := ⟨m % L, Nat.mod_lt m hL⟩
  have hba : b a ≤ N := Finset.le_sup (f := b) (Finset.mem_univ a)
  exact hb a m (lt_of_le_of_lt hba hm) ⟨hs,rfl⟩

/-- A verified common-period eventual truth table suffices for actual
    old count modulus on a single infinite residue submask, unless a
    genuine supplied routine succeeds infinitely often there. -/
theorem periodic_count {W : Type} (V : W→W→Bool)
    (h : Nat→Nat→W) (g : Nat→W) (S : Nat→Prop)
    (L a : Nat) (N : Nat→Nat) (sig : Nat→Nat→Bool)
    (hS : InfiniteOn (fun m => S m ∧ m % L = a))
    (exactTail : ∀ j m, N j ≤ m → S m →
       V (g m) (h j m) = sig j (m % L)) :
    (∃ j, InfiniteOn (fun m => (S m ∧ m % L = a) ∧ V (g m) (h j m) = true)) ∨
    CountModulus V h g (fun m => S m ∧ m % L = a) (fun j => some (N j)) := by
  classical
  by_cases hp : ∃ j, sig j a = true
  · left
    obtain ⟨j,hj⟩:=hp
    refine ⟨j,?_⟩
    intro n
    obtain ⟨m,hm,hs,hr⟩ := hS (max n (N j))
    refine ⟨m,lt_of_le_of_lt (Nat.le_max_left ..) hm,⟨hs,hr⟩,?_⟩
    rw [exactTail j m (le_of_lt (lt_of_le_of_lt (Nat.le_max_right ..) hm)) hs,hr,hj]
  · right
    intro j _
    refine ⟨N j,rfl,List.range (N j),List.nodup_range,List.length_range.le,?_⟩
    intro m hs hv
    apply List.mem_range.mpr
    by_contra hh
    push_neg at hh
    apply hp
    exact ⟨j,by rw [exactTail j m hh hs.1,hs.2] at hv; exact hv⟩

theorem periodic_mask_count {W : Type} (V : W→W→Bool)
    (h : Nat→Nat→W) (g : Nat→W) (S : Nat→Prop)
    (L : Nat) (hL : 0 < L) (N : Nat→Nat) (sig : Nat→Nat→Bool)
    (hS : InfiniteOn S)
    (exactTail : ∀ j m, N j ≤ m → S m →
       V (g m) (h j m) = sig j (m % L)) :
    (∃ j, InfiniteOn (fun m => S m ∧ V (g m) (h j m) = true)) ∨
    ∃ a < L, InfiniteOn (fun m => S m ∧ m % L = a) ∧
      CountModulus V h g (fun m => S m ∧ m % L = a) (fun j => some (N j)) := by
  obtain ⟨a,ha,hinf⟩ := infinite_residue S L hL hS
  rcases periodic_count V h g S L a N sig hinf exactTail with hp|hb
  · left
    obtain ⟨j,hj⟩:=hp
    refine ⟨j,?_⟩
    intro n
    obtain ⟨m,hm,hs,hv⟩:=hj n
    exact ⟨m,hm,hs.1,hv⟩
  · exact Or.inr ⟨a,ha,hinf,hb⟩

#print axioms infinite_residue
#print axioms periodic_count
#print axioms periodic_mask_count
end G3068
