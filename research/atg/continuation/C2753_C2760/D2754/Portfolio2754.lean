import Std
namespace D2754
variable {F W : Type}

def portfolio (sat:F→W→Bool) (fallback:F→W) (gs:List (F→W)) (f:F):W :=
  match gs with
  | []=>fallback f
  | g::rest=>if sat f (g f) then g f else portfolio sat fallback rest f

theorem portfolio_accepts (sat:F→W→Bool) (fallback:F→W)
    (gs:List (F→W)) (f:F) (h:∃ g∈gs,sat f (g f)=true):
    sat f (portfolio sat fallback gs f)=true := by
  induction gs with
  | nil=>simp at h
  | cons g gs ih=>
    unfold portfolio
    split
    · assumption
    · apply ih
      obtain ⟨g',hg',hg⟩:=h
      rcases List.mem_cons.mp hg' with he|hr
      · subst g';contradiction
      · exact ⟨g',hr,hg⟩

def Correct (sat:F→W→Bool) (g:F→W):Prop :=
  ∀ f w,sat f w=true→sat f (g f)=true

theorem portfolio_correct (sat:F→W→Bool) (fallback:F→W)
    (gs:List (F→W)) (h:∃ g∈gs,Correct sat g):
    Correct sat (portfolio sat fallback gs) := by
  intro f w hw
  obtain ⟨g,hg,hc⟩:=h
  exact portfolio_accepts sat fallback gs f ⟨g,hg,hc f w hw⟩

#print axioms portfolio_accepts
#print axioms portfolio_correct
end D2754
