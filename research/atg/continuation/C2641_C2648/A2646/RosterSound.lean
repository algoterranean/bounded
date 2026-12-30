import PaperII
namespace ATG.Cover2646
open ATG.PaperII
abbrev Raw:=Word
abbrev val:=RawParser.verify

-- Same special cases as the original BatchModel.residual on encoded
-- legal component formulas. Use the original exact Selector.fold.
def actualResidual : List CNF→Raw
  | []=>encodeCNF [[]]
  | [f]=>encodeCNF f
  | f::g::rest=>encodeCNF (Selector.family (f::g::rest))

theorem actual_family_negative (fs:List CNF)
    (h:∀f∈fs,∀w,val (encodeCNF f) w=false):
    ∀w,val (encodeCNF (Selector.family fs)) w=false:=by
  intro w
  cases he:val (encodeCNF (Selector.family fs)) w
  · rfl
  · obtain ⟨a,ha,f,hf,hs⟩:=(RawParser.verify_iff _ _).mp he
    have hfe:f=Selector.family fs:=RawParser.formula_encoding_injective hf
    rw [hfe] at hs
    obtain ⟨j,g,b,hget,hv⟩:=(Selector.family_sat_iff fs).mp ⟨a,hs⟩
    have hm:g∈fs:=List.mem_of_getElem? hget
    have htrue:= (Selector.marked_exact g b).trans hv
    have hfalse:=h g hm (b++[true])
    change RawParser.verify (encodeCNF g) (b++[true])=false at hfalse
    rw [hfalse] at htrue
    contradiction

theorem actual_roster_negative (fs:List CNF)
    (h:∀f∈fs,∀w,val (encodeCNF f) w=false):
    ∀w,val (actualResidual fs) w=false:=by
  cases fs with
  | nil=>
    intro w
    have hf:actualResidual []=encodeCNF (Selector.family []) :=rfl
    rw [hf]
    exact actual_family_negative [] h w
  | cons f rest=>
    cases rest with
    | nil=>
      intro w
      exact h f (by simp) w
    | cons g rest=>
      exact actual_family_negative (f::g::rest) h

#print axioms actual_family_negative
#print axioms actual_roster_negative
end ATG.Cover2646
