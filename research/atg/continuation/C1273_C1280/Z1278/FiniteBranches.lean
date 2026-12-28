import Std
set_option autoImplicit false
namespace Z1278

-- First occurrence shared across all branches: every actual YES at that
-- exact raw key excludes failure independently of branch labels.
theorem permanent_yes {Key : Type} (ans : Key → Bool)
    (failed : Key → Prop) (sound : ∀ f, ans f = true → ¬ failed f)
    (f g : Key) (eqKey : f = g) (hyes : ans f = true) :
    ¬ failed g := by
  subst g
  exact sound f hyes

-- Slow-to-fast recovery may refine on a wholly different success set,
-- provided selected keys now safe and old failure invariant preserved.
theorem safe_refinement {Degree : Type}
    (S T : Degree → Prop) (earlierSafe currentSafe : Degree → Prop)
    (subset : ∀ d, T d → S d)
    (old : ∀ d, S d → earlierSafe d)
    (new : ∀ d, T d → currentSafe d) :
    ∀ d, T d → earlierSafe d ∧ currentSafe d :=
  fun d hd => ⟨old d (subset d hd), new d hd⟩

-- The genuine branch need not be identified. Global coverage suffices.
theorem all_paths_safe {Node Path : Type}
    (belongs : Node → Path → Prop) (covered safe : Node → Prop)
    (genuine : Path)
    (coverage : ∀ n, belongs n genuine → covered n)
    (allSafe : ∀ n, covered n → safe n) :
    ∀ n, belongs n genuine → safe n :=
  fun n hn => allSafe n (coverage n hn)

-- A failed actual key exposes a genuine positive witness for late recovery.
theorem failure_exposes_witness {Key Witness : Type}
    (val : Key → Witness → Prop) (f : Key) (w : Witness)
    (negative : Prop) (actualFailed : negative ∧ val f w) :
    ∃ v, val f v :=
  ⟨w, actualFailed.2⟩

-- If every first-key class is safe, all relevant nodes are safe.
theorem first_class_cover {Node Key : Type} (key : Node → Key)
    (relevant : Node → Prop) (first : Key → Prop) (safe : Node → Prop)
    (hasFirst : ∀ n, relevant n → first (key n))
    (classSafe : ∀ f, first f → ∀ n, key n = f → safe n) :
    ∀ n, relevant n → safe n :=
  fun n hn => classSafe (key n) (hasFirst n hn) n rfl

#print axioms permanent_yes
#print axioms safe_refinement
#print axioms all_paths_safe
#print axioms failure_exposes_witness
#print axioms first_class_cover
end Z1278
