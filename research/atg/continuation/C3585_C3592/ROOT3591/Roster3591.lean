import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Selection3591
namespace ROOT3591

/-- If the exact solution count is paid, a duplicate-free list of that length
with only genuine solutions is forced to cover the entire solution set. -/
theorem exact_roster_complete [DecidableEq X] (s : Finset X) (l : List X)
    (hn : l.Nodup) (hm : ∀ x ∈ l, x ∈ s) (hc : l.length = s.card) :
    l.toFinset = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact hm x (List.mem_toFinset.mp hx)
  · rw [List.toFinset_card_of_nodup hn, hc]

/-- Enforcing an exact lexical order also forces a unique certificate word. -/
theorem exact_roster_unique [LinearOrder X] (s : Finset X) (l m : List X)
    (hl : l.Nodup) (hm : m.Nodup)
    (hlm : ∀ x ∈ l, x ∈ s) (hmm : ∀ x ∈ m, x ∈ s)
    (hlc : l.length = s.card) (hmc : m.length = s.card)
    (hls : l.SortedLE) (hms : m.SortedLE) : l = m := by
  apply List.Perm.eq_of_sortedLE hls hms
  apply List.perm_of_nodup_nodup_toFinset_eq hl hm
  rw [exact_roster_complete s l hl hlm hlc, exact_roster_complete s m hm hmm hmc]

def betterLocal (owner : Fin n → C) (x y : Ans n) (i : Fin n) : Prop :=
  (∀ j, j.val < i.val → owner j = owner i → x j = y j) ∧
  x i = false ∧ y i = true

/-- Independent componentwise maxima remain maximal in the interleaved global order. -/
theorem local_max_is_global (owner : Fin n → C) (F : C → Ans n → Prop)
    (x : Ans n) (hx : ∀ c, F c x)
    (hmax : ∀ y i, F (owner i) y → ¬betterLocal owner x y i) :
    best (fun y => ∀ c, F c y) x := by
  refine ⟨hx, ?_⟩
  intro y hy i hb
  exact hmax y i (hy (owner i)) ⟨fun j hj _ => hb.1 j hj,hb.2⟩

#print axioms exact_roster_complete
#print axioms exact_roster_unique
#print axioms local_max_is_global
end ROOT3591
