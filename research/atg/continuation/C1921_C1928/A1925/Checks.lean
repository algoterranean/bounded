import Std
namespace A1925

theorem noAmalgam {α : Type} (positive negative : α → Prop) (F : α)
    (safe : ∀ x, negative x → ¬ positive x)
    (hn : negative F) (hp : positive F) : False := safe F hn hp

theorem sharedOutput {ι ο : Type} (policy : ι → ο) (a b : ι) (h : a = b) :
    policy a = policy b := congrArg policy h

theorem sharedNEGUnsafe {ι : Type} (neg : ι → Prop) (safe : ι → Prop)
    (a b : ι) (h : a = b) (hn : neg a) (bad : neg b → ¬ safe b) : ¬ safe b := by
  apply bad
  simpa only [← h] using hn

theorem coverageBound (coverage neg pos fail invert : Nat)
    (exhaust : coverage ≤ neg + pos) (exposed : neg ≤ fail) (hidden : pos ≤ invert) :
    coverage ≤ fail + invert := by omega

theorem distinctSettlements {α : Type} (valid : α → Prop)
    (neg pos : α → Prop) (F : α) (conflict : neg F → pos F → ¬ valid F)
    (hn : neg F) (hp : pos F) : ¬ valid F := conflict hn hp

#print axioms noAmalgam
#print axioms sharedNEGUnsafe
#print axioms coverageBound
end A1925
