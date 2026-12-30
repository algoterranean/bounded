import Std
/-! Elementary finite atom maximality and one-sided witness sandwich.
Full relative U/T0 lattice and Herbrand claims are external metatheory. -/
namespace ATG.PaperII.Interval1524

def maskExtends {ι:Type} (x y:ι→Bool):Prop:=∀ j,x j=true→y j=true

/-- Maximal allowed positive mask omitting anchor: every added
omitted atom forces the anchor, conditional on the selected positives. -/
theorem maximal_guard {ι:Type} (Accept:(ι→Bool)→Prop) (a:ι) (x:ι→Bool)
    (ha:x a=false)
    (hmax:∀ y,Accept y→maskExtends x y→y a=false→y=x)
    (j:ι) (hj:x j=false) (y:ι→Bool)
    (hy:Accept y) (he:maskExtends x y) (hadd:y j=true): y a=true:=by
  cases h:y a
  · have eq:=hmax y hy he h
    rw [eq,hj] at hadd
    contradiction
  · rfl

/-- Relative negative certificate does not need to compute the
positive support witnesses in the code; actual existence suffices. -/
theorem conditional_transport {F A P:Type} (vf:F→Prop) (va:A→Prop) (vp:P→Prop)
    (transport:∀ f p,vf f→vp p→∃ a,va a)
    (positive:∃ p,vp p) (omitted:¬∃ a,va a): ¬∃ f,vf f:=by
  intro h
  obtain ⟨f,hf⟩:=h
  obtain ⟨p,hp⟩:=positive
  exact omitted (transport f p hf hp)

/-- The code may classify by lower necessary and upper sufficient
conditions without reconstructing an exact raw equivalence. -/
theorem negative_sandwich {F L:Prop} (h:F→L) (hn:¬L):¬F:=fun hf=>hn (h hf)

theorem positive_sandwich {F U:Prop} (h:U→F) (hp:U):F:=h hp

theorem closed_sandwich {F L U:Prop} (hL:F→L) (hU:U→F) (hclose:L↔U):F↔L:=by
  exact ⟨hL,fun hl=>hU (hclose.mp hl)⟩

/-- Guarded branch construction's abstract support implication. -/
theorem disjunctive_fixture (A B G:Prop):
    (A∧B→A∧(B∨G)) ∧ (A∧(B∨G)→A):=by
  constructor
  · intro h
    exact ⟨h.1,Or.inl h.2⟩
  · exact And.left

#print axioms maximal_guard
#print axioms conditional_transport
#print axioms closed_sandwich
end ATG.PaperII.Interval1524
