import PaperIStandardUDec

/-! Ordinary finite exhaustive witness range for the literal standard SAT
predicate, for arbitrary words rather than just emitted CNFs. -/
set_option maxHeartbeats 1000000
namespace PaperI.StandardSATBound
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixReverse
open PaperI.ActualDecisionSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section

theorem std_raw_assignment_bound {V A : stdCanonical.Str}
    (h : Eval stdCanonical (fun _=>stdCanonical.zero) (rawInputs stdCanonical V A) actualRawVerifierFormula) :
    A.val.length≤V.val.length+2 := by
  let s := rawInputs stdCanonical V A
  let BF:=basic_facts stdCanonical std_satisfies_V0 s
  obtain ⟨N,hN⟩:=(actualRawVerifierFormula_semI BF std_satisfies_V0 s (fun _=>stdCanonical.zero)).mp h
  obtain ⟨hV,hm,hg,cap,hA,hmark,hbound,⟨start,L,i,p,hc,hl⟩,hsat⟩:=hN
  have hcL := (clauseWindow_boundsI BF std_satisfies_V0 s N start L hc).2.1
  have hcapL := (rawLiteral_boundsI BF std_satisfies_V0 s N start L i cap p hl).2.1
  change (show Nat from L)≤(show Nat from N) at hcL
  change (show Nat from cap)≤(show Nat from L) at hcapL
  have h3 : (show Nat from nv stdCanonical 3)=3 := std_nvI 3
  have hV' : V.val.length=3*(show Nat from N)+1 := by
    change V.val.length=(show Nat from nv stdCanonical 3)*(show Nat from N)+1 at hV
    rw [Nat.mul_comm] at hV ⊢
    exact hV.trans (congrArg (fun z : Nat=>(show Nat from N)*z+1) h3)
  change A.val.length=(show Nat from cap)+1+1 at hA
  omega

theorem std_raw_sat_bounded (V : stdCanonical.Str) :
    RawSatI stdCanonical V↔∃ A : stdCanonical.Str,A.val.length≤V.val.length+2 ∧
      Eval stdCanonical (fun _=>stdCanonical.zero) (rawInputs stdCanonical V A) actualRawVerifierFormula := by
  constructor
  · rintro ⟨A,hA⟩;exact ⟨A,std_raw_assignment_bound hA,hA⟩
  · rintro ⟨A,_,hA⟩;exact ⟨A,hA⟩

#print axioms std_raw_assignment_bound
#print axioms std_raw_sat_bounded
end
end PaperI.StandardSATBound
