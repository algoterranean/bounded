import PaperIIINativeSelectorEdge

namespace ATGPaperIIINativeSelectorEdgeSound
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge
open ATG.GuardedResourcePrograms

theorem native_edge_at_descriptor (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M)
    (z u extra : M.Num) (S : Selector M) (hS : SelectorBound M (n 5) S) (he : M.le extra (n 0)) :
    Edge M nativeSelectorAnd n s z u (clauseKey M S extra) ↔
      ((∃ x,M.le x (n 0) ∧ ∃ p,M.le p M.one ∧ u=literalKey M x p ∧
        Req M (n 2) (n 3) (n 4) S x (p=M.zero)) ∨ extra=suc M u) := by
  let BF:=basic_facts M HV s
  rw [nativeSelectorAnd_sem]
  constructor
  · rintro ⟨A,hA,e,he',hkey,h⟩
    obtain ⟨h1,h2⟩ := pairM_injective BF HV s _ _ _ _ hkey
    have heq := selectorKey_injective M HV s S A h1
    subst A e
    exact h
  · intro h; exact ⟨S,hS,extra,he,rfl,h⟩

/-- All nine actual old-row literals of a selected descriptor, and a
    possible extra old-row literal for copy/preserve operations, are precisely
    the conjunction evaluated by the actual MCVP DNF edge interpreter.
    The only bound needed is that their encoded rails fit the shared width. -/
theorem native_clause_conjunction (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (z extra : M.Num) (S : Selector M)
    (hS : SelectorBound M (n 5) S) (he : M.le extra (n 0))
    (P : M.Num→Prop) (Y : M.Num→Prop)
    (rails : ∀ x p,M.le p M.one→(Y (literalKey M x p) ↔ (P x ↔ p=M.zero)))
    (bound : ∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→
      M.le x (n 0) ∧ strict M (literalKey M x p) (n 0)) :
    (∀ u,strict M u (n 0)→Edge M nativeSelectorAnd n s z u (clauseKey M S extra)→Y u) ↔
    (∀ x b,Req M (n 2) (n 3) (n 4) S x b→(P x ↔ b)) ∧
      (∀ u,strict M u (n 0)→extra=suc M u→Y u) := by
  classical
  let BF:=basic_facts M HV s
  have hone : M.one≠M.zero := by rw [← nv_one BF HV s]; exact nv_ne BF 1 0 (by decide)
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · intro x b hreq
      by_cases hb:b
      · have hEq : b=(M.zero=M.zero) := propext (by simp [hb])
        rw [hEq] at hreq
        have hp : M.le M.zero M.one := BF.B9 _
        obtain ⟨hx,hu⟩ := bound x M.zero hp hreq
        have hEdge := (native_edge_at_descriptor M HV n s z _ extra S hS he).mpr (Or.inl ⟨x,hx,M.zero,hp,rfl,hreq⟩)
        exact (rails x M.zero hp).mp (H _ hu hEdge) |>.trans (Iff.of_eq hEq.symm)
      · have hEq : b=(M.one=M.zero) := propext (by simp [hb,hone])
        rw [hEq] at hreq
        have hp := le_refl BF M.one
        obtain ⟨hx,hu⟩ := bound x M.one hp hreq
        have hEdge := (native_edge_at_descriptor M HV n s z _ extra S hS he).mpr (Or.inl ⟨x,hx,M.one,hp,rfl,hreq⟩)
        exact (rails x M.one hp).mp (H _ hu hEdge) |>.trans (Iff.of_eq hEq.symm)
    · intro u hu he'
      exact H u hu ((native_edge_at_descriptor M HV n s z u extra S hS he).mpr (Or.inr he'))
  · rintro ⟨H,Hextra⟩ u hu hEdge
    rcases (native_edge_at_descriptor M HV n s z u extra S hS he).mp hEdge with ⟨x,_,p,hp,heq,hreq⟩|he'
    · rw [heq]
      exact (rails x p hp).mpr (H x (p=M.zero) hreq)
    · exact Hextra u hu he'

theorem native_clause_selected (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (z extra : M.Num) (S : Selector M)
    (hS : SelectorBound M (n 5) S) (he : M.le extra (n 0))
    (P : M.Num→Prop) (Y : M.Num→Prop)
    (rails : ∀ x p,M.le p M.one→(Y (literalKey M x p) ↔ (P x ↔ p=M.zero)))
    (bound : ∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→
      M.le x (n 0) ∧ strict M (literalKey M x p) (n 0))
    (hs : StaticSelected M (n 2) (n 3) (n 4) z (s 0) S) :
    (∀ u,strict M u (n 0)→Edge M nativeSelectorAnd n s z u (clauseKey M S extra)→Y u) ↔
    Selected M (n 2) (n 3) (n 4) z (s 0) P S ∧
      (∀ u,strict M u (n 0)→extra=suc M u→Y u) := by
  rw [native_clause_conjunction M HV n s z extra S hS he P Y rails bound,
    selected_dnf M HV s]
  simp [hs]

end ATGPaperIIINativeSelectorEdgeSound
#print axioms ATGPaperIIINativeSelectorEdgeSound.native_edge_at_descriptor
#print axioms ATGPaperIIINativeSelectorEdgeSound.native_clause_conjunction
#print axioms ATGPaperIIINativeSelectorEdgeSound.native_clause_selected
