import Std
namespace L2294
variable {F W H C : Type}
variable (Val : F→W→Prop) (Term Live : F→H→Prop)
variable (Yes : H→Bool) (Out : H→W)
def Bad : Prop := (∃ f h, Live f h) ∨ ∃ f h w,Term f h ∧ Yes h=false ∧ Val f w
def Q (f:F) (w:W) (h:H) : Prop :=
 Term f h ∧ ((Yes h=true ∧ Val f (Out h)) ∨ (Yes h=false ∧ ¬Val f w))
theorem no_bad_cover {COV:F→C→Prop}
    (safe:∀ f h,Term f h→Yes h=true→Val f (Out h))
    (build:∀ f c,COV f c→∃ h,Term f h ∨ Live f h)
    (cover:∀ f,∃ c,COV f c)
    (nb:¬Bad Val Term Live Yes) :
    ∀ f w,∃ h,Q Val Term Yes Out f w h := by
  intro f w
  obtain ⟨c,hc⟩:=cover f
  obtain ⟨h,hh⟩:=build f c hc
  cases hh with
  | inr hl => exact False.elim (nb (Or.inl ⟨f,h,hl⟩))
  | inl ht =>
    refine ⟨h,ht,?_⟩
    cases he : Yes h with
    | true => exact Or.inl ⟨rfl,safe f h ht he⟩
    | false => exact Or.inr ⟨rfl,fun hw=>nb (Or.inr ⟨f,h,w,ht,he,hw⟩)⟩
theorem passing_implies_cover {COV:F→C→Prop} (w0:W)
    (get:∀ f h,Term f h→∃ c,COV f c)
    (allq:∀ f w,∃ h,Q Val Term Yes Out f w h) :
    ∀ f,∃ c,COV f c := by
  intro f
  obtain ⟨h,hq⟩:=allq f w0
  exact get f h hq.1
theorem cap_or_terminal_carrier {COV:F→C→Prop}
    (build:∀ f c,COV f c→∃ h,Term f h ∨ Live f h)
    (get:∀ f h,Term f h ∨ Live f h→∃ c,COV f c) :
    (∀ f,∃ c,COV f c) ↔ ∀ f,∃ h,Term f h ∨ Live f h := by
  constructor
  · intro h f
    obtain ⟨c,hc⟩:=h f
    exact build f c hc
  · intro h f
    obtain ⟨z,hz⟩:=h f
    exact get f z hz
theorem insufficient_live (T cap paid : Nat) (h:T=paid) (hp:paid<cap) : T≠cap := by omega
theorem terminal_at_boundary (T cap paid : Nat) (h:T≤paid) (hp:paid=cap):T≤cap := by omega
#print axioms no_bad_cover
#print axioms passing_implies_cover
#print axioms cap_or_terminal_carrier
#print axioms insufficient_live
#print axioms terminal_at_boundary
end L2294
