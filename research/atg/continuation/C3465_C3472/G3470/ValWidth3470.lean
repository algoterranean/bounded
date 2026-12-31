import ParamCook3470

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace G3470
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixBudget PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
open scoped Classical

theorem val_width (M:Model)(H:Satisfies M V0.Axiom)(V A:M.Str)(ν:NEnv M)
    (h:Eval M ν (rawInputs M V A) ordinaryRawVerifierFormula) :
    M.le (M.length A) (suc M (M.length V)) := by
  let s:=rawInputs M V A
  let F:=basic_facts M H s
  rcases h with h|h
  · obtain ⟨N,hg⟩:=(actualRawVerifierFormula_semI F H s ν).mp h
    change GlobalRawVerifier M V A N at hg
    obtain ⟨hV,hm,hgr,cap,hA,hAm,hwidth,⟨start,L,i,p,hc,hl⟩,hsat⟩:=hg
    obtain ⟨_,hL,_⟩:=clauseWindow_boundsI F H s N start L hc
    obtain ⟨_,hcap,_⟩:=rawLiteral_boundsI F H s N start L i cap p hl
    have hb:=le_trans F H s _ _ _ hcap hL
    have h13:M.le M.one (nv M 3) := by rw [←nv_one F H s];exact nv_le F 1 3 (by decide)
    have hn:=mul_mono F H s M.one (nv M 3) N h13
    rw [mul_comm F H s M.one N,mul_oneI F H s] at hn
    have hh:=le_trans F H s _ _ _ hb hn
    rw [hA,hV]
    exact add_le_add_right F H s _ _ M.one (add_le_add_right F H s _ _ M.one hh)
  · change M.length V=M.one ∧ M.bit M.zero V ∧
      M.length A=M.one ∧ M.bit M.zero A at h
    rw [h.1,h.2.2.1]
    exact F.B8 _ _

-- This is the actual historical verifier, not a witness relation assumed
-- to be padded or polynomially bounded in an ambient standard model.
theorem bounded_ordinary_sat (M:Model)(H:Satisfies M V0.Axiom)(V:M.Str) :
    OrdinarySatI M V ↔ ∃ A:M.Str,M.le (M.length A) (suc M (M.length V))∧
      Eval M (fun _=>M.zero) (rawInputs M V A) ordinaryRawVerifierFormula := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨A,val_width M H V A _ h,h⟩
  · rintro ⟨A,_,h⟩
    exact ⟨A,h⟩

#print axioms val_width
#print axioms bounded_ordinary_sat
end G3470
