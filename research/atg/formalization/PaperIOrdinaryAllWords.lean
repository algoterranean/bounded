import PaperIStandardGrammarConverse

/-! Exact ordinary raw grammar and SAT parser semantics on ALL standard
canonical words, including malformed encodings and empty conjunctions. -/
namespace PaperI.OrdinaryAllWords
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.PaperII
open PaperI.Native PaperI.NativeFormula PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixReverse
open PaperI.OrdinaryVerifier PaperI.OrdinaryRawSemantic PaperI.StandardGrammarConverse
open PaperI.OrdinaryUDecStandard PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section

theorem valid_iff_encoded (V : stdCanonical.Str) :
    RawValidI stdCanonical V ↔ ∃ f : CNF,V.val=encodeCNF f := by
  constructor
  · intro h;obtain ⟨N,f,hL,hm,hg,hd,he⟩:=recover_valid V h;exact ⟨f,he⟩
  · rintro ⟨f,he⟩;exact encoded_raw_valid V f he

theorem ordinarySat_valid (V : stdCanonical.Str) (h:OrdinarySatI stdCanonical V) :
    RawValidI stdCanonical V := by
  obtain ⟨A,h⟩:=h
  change Eval stdCanonical _ _ actualRawVerifierFormula ∨ Eval stdCanonical _ _ emptyCase at h
  rcases h with h|h
  · let s:=rawInputs stdCanonical V A
    let BF:=basic_facts stdCanonical std_satisfies_V0 s
    obtain ⟨N,hN⟩:=(actualRawVerifierFormula_semI BF std_satisfies_V0 s (fun _=>stdCanonical.zero)).mp h
    exact ⟨N,hN.1,hN.2.1,hN.2.2.1⟩
  · have hL : V.val.length=1 := h.1
    have hb : bitAt V.val 0 := h.2.1
    have he : V.val=[true] := by
      cases hv:V.val with
      | nil=>rw [hv] at hL;simp at hL
      | cons b rest=>
        rw [hv] at hL hb
        have hr : rest=[] := by simpa using hL
        subst rest
        cases b <;> simp [bitAt] at hb ⊢
    exact encoded_raw_valid V [] he

theorem ordinary_sat_parser_all (V : stdCanonical.Str) :
    OrdinarySatI stdCanonical V ↔ ∃ a : Bits,RawParser.verify V.val (mark a)=true := by
  constructor
  · intro h
    obtain ⟨f,he,hSat⟩:=actual_ordinary_parser_exact V (ordinarySat_valid V h)
    exact hSat.mp h
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,f,hf,hsem⟩:=(RawParser.verify_iff V.val (mark a)).mp ha
    have hV:=encoded_raw_valid V f hf.symm
    obtain ⟨f',he,hSat⟩:=actual_ordinary_parser_exact V hV
    exact hSat.mpr ⟨a,ha⟩

#print axioms valid_iff_encoded
#print axioms ordinarySat_valid
#print axioms ordinary_sat_parser_all
end
end PaperI.OrdinaryAllWords
