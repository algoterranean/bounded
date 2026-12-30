import Std

namespace L1748

theorem smallerUnsafe (h k j : Nat) (hk : h ≤ k) (kj : k < j) : h < j :=
  Nat.lt_of_le_of_lt hk kj

theorem cutoffAccept (grade r b : Nat) (hr : grade ≤ r) (hb : r < b) : grade ≤ b :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt hr hb)

theorem finiteCutoff (r : Nat) (safe : Nat → Prop) (hs : ∀ n, safe n) :
    ∃ b, r < b ∧ safe b := ⟨r+1, Nat.lt_succ_self r, hs (r+1)⟩

theorem finiteRankNotGlobal (r : Nat) :
    ∃ bad : Nat → Prop, (∀ j, j ≤ r → ¬ bad j) ∧ bad (r+1) := by
  refine ⟨fun j => j = r+1, ?_, rfl⟩
  intro j hj he
  subst j
  exact Nat.not_succ_le_self r hj

theorem safeCutoffVerifier (S V : Nat → Prop) (b : Nat)
    (hs : ∀ j, j ≤ b → S j → ¬ V j) (j : Nat) (h : j ≤ b ∧ S j) : ¬ V j :=
  hs j h.1 h.2

#print axioms smallerUnsafe
#print axioms cutoffAccept
#print axioms finiteCutoff
#print axioms finiteRankNotGlobal
#print axioms safeCutoffVerifier
end L1748
namespace L1748

theorem leastBadCutoff (bad : Nat → Prop) (r j : Nat)
    (hmin : ∀ k, bad k → r ≤ k) (hj : j < r) : ¬ bad j := by
  intro hb
  exact Nat.not_le_of_gt hj (hmin j hb)

#print axioms leastBadCutoff
end L1748
