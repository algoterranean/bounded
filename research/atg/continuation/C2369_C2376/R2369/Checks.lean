import Std
namespace R2369

-- Any repeated native NO cannot pass a genuine satisfying challenge.
theorem no_repeat_pass (Val Yes Pass : Prop)
    (rule : Pass → Yes ∨ ¬Val)
    (hn : ¬Yes) (hv : Val) : ¬Pass := by
  intro hp
  rcases rule hp with hy | hnv
  exact hn hy
  exact hnv hv

-- If a code has no output membership outside a complete support list,
-- a single absent true key refutes totality for that code.
theorem outsider {F : Type} (support : F → Prop) (sat : F → Prop)
    (terminalPass : F → Prop)
    (h : ∀ f, terminalPass f → sat f → support f)
    (f : F) (hs : sat f) (ho : ¬support f) : ¬terminalPass f :=
  fun hp => ho (h f hp hs)

theorem missing_count (candidates covered budget : Nat)
    (hc : covered ≤ budget) (h : budget < candidates) :
    0 < candidates - covered := by omega

theorem trim_catalogue (mask excluded bad floor : Nat)
    (hm : 3*floor ≤ mask) (he : excluded ≤ floor)
    (hb : bad ≤ floor) : floor ≤ mask - excluded - bad := by omega

-- Finite supports do not lose more than one key per catalogue item if
-- canonical forced-key encoder is injective. This is the local collision proof.
theorem no_two_hits {A F : Type} (key : A → F)
    (inj : ∀ a b, key a = key b → a = b)
    (a b : A) (f : F) (ha : key a = f) (hb : key b = f) :
    a = b := inj a b (ha.trans hb.symm)

theorem stable_no_conflict {F W : Type}
    (Val : F → W → Prop) (Good : F → W → Prop)
    (no : F) (w : W) (hv : Val no w)
    (rule : ∀ z, Good no z → ¬Val no z) : ¬Good no w :=
  fun h => rule w h hv

#print axioms no_repeat_pass
#print axioms outsider
#print axioms missing_count
#print axioms trim_catalogue
#print axioms no_two_hits
#print axioms stable_no_conflict
end R2369
