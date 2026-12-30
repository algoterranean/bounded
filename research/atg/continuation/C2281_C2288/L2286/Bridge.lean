import Std
namespace L2286
variable {E F W H : Type}
variable (Val : F → W → Prop) (Terminal : E → F → H → Prop)
variable (Yes : H → Bool) (Extract : H → W)
def Bad (e : E) : Prop := ∃ f h w, Terminal e f h ∧ Yes h=false ∧ Val f w
def SafeQ (e : E) (f : F) (w : W) (h : H) : Prop :=
 Terminal e f h ∧ ((Yes h=true ∧ Val f (Extract h)) ∨ (Yes h=false ∧ ¬Val f w))
theorem represented_history_suffices (e : E)
    (safe : ∀ f h, Terminal e f h → Yes h=true → Val f (Extract h))
    (nb : ¬Bad Val Terminal Yes e)
    (total : ∀ f,∃ h,Terminal e f h) :
    ∀ f w,∃ h,SafeQ Val Terminal Yes Extract e f w h := by
  intro f w
  obtain ⟨h,ht⟩ := total f
  refine ⟨h,ht,?_⟩
  cases he : Yes h with
  | false => exact Or.inr ⟨rfl,fun hv => nb ⟨f,h,w,ht,he,hv⟩⟩
  | true => exact Or.inl ⟨rfl,safe f h ht he⟩
theorem bad_from_q_failure (e : E)
    (safe : ∀ f h, Terminal e f h → Yes h=true → Val f (Extract h))
    (total : ∀ f,∃ h,Terminal e f h)
    (failure : ∃ f w,∀ h, ¬SafeQ Val Terminal Yes Extract e f w h) :
    Bad Val Terminal Yes e := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨f,w,hw⟩ := failure
  obtain ⟨h',hq⟩ := represented_history_suffices Val Terminal Yes Extract e safe h total f w
  exact hw h' hq
theorem no_bad_failure_missing_history (e : E)
    (safe : ∀ f h, Terminal e f h → Yes h=true → Val f (Extract h))
    (nb : ¬Bad Val Terminal Yes e)
    (failure : ∃ f w,∀ h, ¬SafeQ Val Terminal Yes Extract e f w h) :
    ¬∀ f,∃ h,Terminal e f h := by
  intro total
  exact nb (bad_from_q_failure Val Terminal Yes Extract e safe total failure)
theorem carrier_equivalence {C : Type} (Ready : F→C→Prop) (Exec : F→H→Prop)
    (build : ∀ f c,Ready f c→∃ h,Exec f h)
    (extract : ∀ f h,Exec f h→∃ c,Ready f c) :
    (∀ f,∃ c,Ready f c) ↔ (∀ f,∃ h,Exec f h) := by
  constructor
  · intro h f
    obtain ⟨c,hc⟩:=h f
    exact build f c hc
  · intro h f
    obtain ⟨x,hx⟩:=h f
    exact extract f x hx
theorem source_false_no_reversal (f : F) (w : W) (hv : Val f w) :
    (true=true ∧ Val f w) ∧ ¬(true=false ∧ Val f w) :=
  ⟨⟨rfl,hv⟩, fun h => Bool.noConfusion h.1⟩
#print axioms represented_history_suffices
#print axioms bad_from_q_failure
#print axioms no_bad_failure_missing_history
#print axioms carrier_equivalence
#print axioms source_false_no_reversal
end L2286
