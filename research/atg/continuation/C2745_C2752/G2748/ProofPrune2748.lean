import BinaryPVProof
namespace ATG.G2748.Proof
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
noncomputable section

-- A is prior mismatch disjunction, E is the supplied preimage equality,
-- C is suffix disjunction. Under legal prior history, E is provable.
-- Exact historical proof rules delete the false middle mismatch.
theorem eliminate {n:Nat}(Γ:List (Form n))(A E C:Form n)
    (h:Derives Γ (.or A (.or (.not E) C)))
    (hinv:Derives (.not A::Γ) E):Derives Γ (.or A C):=by
  apply Derives.orE h
  · apply Derives.orL;exact Derives.hyp (by simp)
  · let D:=.or (.not E) C::Γ
    have hh:Derives D (.or (.not E) C):=Derives.hyp (by simp [D])
    apply Derives.orE hh
    · apply Derives.orL
      apply Derives.dne
      apply Derives.notI
      have he:Derives (.not A::.not E::D) E:=by
        apply Derives.weak _ hinv
        intro p hp
        simp only [List.mem_cons] at hp ⊢
        rcases hp with rfl|hp
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp [D,hp]))
      exact Derives.notE (Derives.hyp (by simp)) he
    · apply Derives.orR;exact Derives.hyp (by simp)

-- Original response variable is de Bruijn 0. The inverse term contains
-- only remaining variables/history. This genuinely substitutes all later
-- uses of the raw response, not just the deleted atom.
theorem substitute_and_remove {n:Nat}(Γ:List (Form (n+1)))(A E C:Form (n+1))(r:Term n)
    (h:Derives Γ (.or A (.or (.not E) C)))
    (hinv:Derives (.not (instanceOf A r)::Γ.map (subst (plug r))) (instanceOf E r)):
    Derives (Γ.map (subst (plug r))) (.or (instanceOf A r) (instanceOf C r)):=by
  have hs:=Derives.sub (plug r) h
  exact eliminate _ _ _ _ hs hinv

-- Leading mismatch with no previous query: direct equality suffices.
theorem remove_first {n:Nat}(Γ:List (Form n))(E C:Form n)
    (h:Derives Γ (.or (.not E) C))(e:Derives Γ E):Derives Γ C:=by
  apply Derives.orE h
  · apply Derives.falseE
    exact Derives.notE (Derives.hyp (by simp)) (Derives.weak (by intro p hp; simp [hp]) e)
  · exact Derives.hyp (by simp)

theorem substitute_first {n:Nat}(Γ:List (Form (n+1)))(E C:Form (n+1))(r:Term n)
    (h:Derives Γ (.or (.not E) C))(e:Derives (Γ.map (subst (plug r))) (instanceOf E r)):
    Derives (Γ.map (subst (plug r))) (instanceOf C r):=by
  exact remove_first _ _ _ (Derives.sub (plug r) h) e

#print axioms eliminate
#print axioms substitute_and_remove
#print axioms remove_first
#print axioms substitute_first
end
end ATG.G2748.Proof
