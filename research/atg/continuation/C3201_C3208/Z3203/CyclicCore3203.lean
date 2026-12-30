import Std
universe u
namespace ATG.Cyclic3203

/-- Exact cyclic-vector injectivity for a commuting family of operators.
The statement is stronger than linear maps: it is a pointwise function
identity, and needs only a surjective orbit at v. -/
theorem cyclic_injective {V : Type u} (S : (V→V)→Prop) (v:V)
    (hc : ∀ X Y,S X→S Y→∀ w,X (Y w)=Y (X w))
    (hcyc : ∀ w,∃ W,S W∧W v=w)
    (X Y:V→V) (hx:S X)(hy:S Y)(he:X v=Y v) : X=Y := by
  funext w
  obtain ⟨W,hw,rfl⟩:=hcyc w
  rw [hc X W hx hw,hc Y W hy hw,he]

/-- Commutativity plus a cyclic vector automatically gives composition
closure. No separate closure premise or normalization oracle. -/
theorem cyclic_closed {V:Type u}(S:(V→V)→Prop)(v:V)
    (hc:∀ X Y,S X→S Y→∀ w,X (Y w)=Y (X w))
    (hcyc:∀ w,∃ W,S W∧W v=w)
    (X Y:V→V)(hx:S X)(hy:S Y): S (fun w=>X (Y w)) := by
  obtain ⟨Z,hz,he⟩:=hcyc (X (Y v))
  have eq: (fun w=>X (Y w))=Z := by
    funext w
    obtain ⟨W,hw,rfl⟩:=hcyc w
    rw [hc Y W hy hw,hc X W hx hw,hc Z W hz hw,he]
  rw [eq];exact hz

-- The evaluation map then respects the regular action exactly.
theorem cyclic_regular {V:Type u}(S:(V→V)→Prop)(v:V)
    (hc:∀ X Y,S X→S Y→∀ w,X (Y w)=Y (X w))
    (hcyc:∀ w,∃ W,S W∧W v=w)
    (X Y:V→V)(hx:S X)(hy:S Y):
    ∃ Z, (S Z∧Z v=X (Y v)) ∧ ∀ W, (S W∧W v=X (Y v)) → W=Z := by
  refine ⟨(fun w=>X (Y w)),⟨cyclic_closed S v hc hcyc X Y hx hy,rfl⟩,?_⟩
  intro Z hZ
  exact cyclic_injective S v hc hcyc Z (fun w=>X (Y w)) hZ.1
    (cyclic_closed S v hc hcyc X Y hx hy) hZ.2

#print axioms cyclic_injective
#print axioms cyclic_closed
#print axioms cyclic_regular
end ATG.Cyclic3203
