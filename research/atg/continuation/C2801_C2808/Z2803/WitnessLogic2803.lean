import Std
namespace Z2803

variable {X Y Z : Type} {n:Nat}
variable (B:Fin n→Z→Prop) (A:X→Y→Prop)

def Witness (x:X)(w:Y⊕(Fin n×Z)):Prop:=
  match w with
  | .inl y=>A x y
  | .inr (i,z)=>¬B i z

theorem discharge_universals (h:(∀i z,B i z)→∀x,∃y,A x y):
    ∀x,∃w,Witness B A x w:=by
  classical
  intro x
  by_cases hb:∀i z,B i z
  · obtain ⟨y,hy⟩:=h hb x
    exact ⟨.inl y,hy⟩
  · have hn:∃i z,¬B i z:=by
      apply Classical.byContradiction
      intro hbad
      apply hb
      intro i z
      exact Classical.byContradiction (fun hz=>hbad ⟨i,z,hz⟩)
    obtain ⟨i,z,hz⟩:=hn
    exact ⟨.inr (i,z),hz⟩

theorem true_branch (hb:∀i z,B i z)(x:X)(w:Y⊕(Fin n×Z))(h:Witness B A x w):
    ∃y,A x y:=by
  cases w with
  | inl y=>exact ⟨y,h⟩
  | inr iz=>exact False.elim (h (hb iz.1 iz.2))

def project (d:Y)(w:Y⊕(Fin n×Z)):Y:=
  match w with | .inl y=>y | .inr _=>d

theorem true_projection (hb:∀i z,B i z)(x:X)(d:Y)(w:Y⊕(Fin n×Z))
    (h:Witness B A x w):A x (project d w):=by
  cases w with
  | inl y=>exact h
  | inr iz=>exact False.elim (h (hb iz.1 iz.2))

-- Abstract local search instance with literal natural cost descent.
-- This confirms correctness from a minimum-cost feasible witness,
-- not a formalized T₂¹ object-language proof of minimization.
variable {S:Type} (Feas:S→Prop) (next:S→S) (cost:S→Nat)
theorem minimum_is_local (step:∀s,Feas s→Feas (next s)∧(next s=s∨cost (next s)<cost s))
    (s:S)(hs:Feas s)(min:∀t,Feas t→cost s≤cost t):next s=s:=by
  obtain ⟨hn,h⟩:=step s hs
  rcases h with h|h
  · exact h
  · exact False.elim (Nat.not_lt_of_ge (min _ hn) h)

#print axioms discharge_universals
#print axioms true_branch
#print axioms true_projection
#print axioms minimum_is_local
end Z2803
