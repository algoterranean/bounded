import Std
namespace R3041
variable {A W : Type}
def Matrix (Visible : A→Prop) (V : A→W→Prop) (a : A) (z w : W) :=
  Visible a ∧ V a w ∧ ¬V a z

theorem universal_strategy_lift (Visible : A→Prop) (V : A→W→Prop)
    (s : A→W) (win : ∀ a w,¬Matrix Visible V a (s a) w)
    {a : A} (ha : Visible a) {w : W} (hw : V a w) :
    V a (s a) := by
  classical
  by_cases hz : V a (s a)
  · exact hz
  · exact False.elim (win a w ⟨ha,hw,hz⟩)

theorem universal_strategy_negative (Visible : A→Prop) (V : A→W→Prop)
    (s : A→W) (win : ∀ a w,¬Matrix Visible V a (s a) w)
    {a : A} (ha : Visible a) (hz : ¬V a (s a)) :
    ∀ w,¬ V a w := fun w hw => win a w ⟨ha,hw,hz⟩

theorem row_certificate_iff (Visible : A→Prop) (V : A→W→Prop)
    (s : A→W) :
    (∀ a w,¬Matrix Visible V a (s a) w) ↔
    (∀ a,Visible a→((∃w,V a w)→V a (s a))) := by
  constructor
  · intro h a ha hw
    obtain ⟨w,hw⟩ := hw
    exact universal_strategy_lift Visible V s h ha hw
  · intro h a w hm
    exact hm.2.2 (h a hm.1 ⟨w,hm.2.1⟩)

#print axioms universal_strategy_lift
#print axioms universal_strategy_negative
#print axioms row_certificate_iff
end R3041
