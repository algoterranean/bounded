import PaperIConventionalSourceForward

/-! Invalid source output is allowed to contain arbitrarily many already
emitted complete native tokens. A single extra bit at a token boundary
guarantees rejection by the actual native parser, for every assignment. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native
set_option maxHeartbeats 800000

theorem all_native_length (f:ATG.PaperII.CNF) : (encodeCNF f).length%3=1 := by
  let g:F := f.map (fun c=>c.map (fun l=>⟨l.zeroBasedName,l.positive⟩))
  have hg:convertFormula g=f:=by
    unfold g convertFormula convertClause
    induction f with
    | nil=>rfl
    | cons c f ih=>
      simp only [List.map_cons,List.cons.injEq,ih,and_true]
      induction c with
      | nil=>rfl
      | cons l c ih=>cases l;simp [convertLiteral,ih]
  rw [←hg,converted_formula_length]
  omega

theorem poisoned_unsat (v:Word) (hv:v.length%3=1) :
    ¬∃ a:Word,RawParser.verify (mark v) (mark a)=true := by
  rintro ⟨a,ha⟩
  obtain ⟨bits,_,f,hf,h⟩:=(RawParser.verify_iff _ _).mp ha
  have hh:=congrArg List.length hf
  have hlen:=all_native_length f
  simp [mark] at hh
  omega

theorem valid_forward_sat (w:BitString) (g:F) (hg:Decoded 0 [] [] w g) :
    SATLanguage (WordCode.code w) ↔ ∃ a:Word,RawParser.verify (mark (forwardTranslate w)) (mark a)=true := by
  obtain ⟨hb,he⟩:=stream_decoded hg w.length le_rfl
  have hcore:forwardTranslate w=orderedCore g:=by simpa [forwardPrefix,orderedCore,orderedFormula,convertFormula,forwardTranslate] using he
  have hm:mark (forwardTranslate w)=encodeCNF (convertFormula (orderedFormula g)):=by rw [hcore];rfl
  rw [hm,←native_sat_exact,ordered_sat]
  constructor
  · intro h
    obtain ⟨f,hf,hs⟩:=decoded_sat_of_source w h
    have he:g=f:=Option.some.inj ((decode_exact _ _).mpr hg |>.symm.trans hf)
    simpa [he] using hs
  · exact source_sat_of_decoded w g ((decode_exact _ _).mpr hg)

theorem source_none_unsat (w:BitString) (h:decode w=none) :
    ¬SATLanguage (WordCode.code w) := by
  intro hs
  obtain ⟨g,hg,_⟩:=decoded_sat_of_source w hs
  rw [h] at hg
  contradiction

/-- A physical translation may emit any poisoned prefix on malformed input.
Only its successful output is fixed. This removes the earlier needless
requirement that the append-only machine reproduce a fixed reverse-order
output and erase it upon malformed input. -/
theorem source_translation_sat (w:BitString) (v:Word)
    (hgood:∀ g,Decoded 0 [] [] w g→v=orderedCore g)
    (hbad:decode w=none→v.length%3=1) :
    SATLanguage (WordCode.code w) ↔ ∃ a:Word,RawParser.verify (mark v) (mark a)=true := by
  cases hd:decode w with
  | none=>exact ⟨fun hs=>(source_none_unsat w hd hs).elim,fun ht=>(poisoned_unsat v (hbad hd) ht).elim⟩
  | some g=>
    have hg:Decoded 0 [] [] w g:=(decode_exact _ _).mp hd
    have he:=hgood g hg
    obtain ⟨_,hf⟩:=stream_decoded hg w.length le_rfl
    have hcore:forwardTranslate w=orderedCore g:=by simpa [forwardPrefix,orderedCore,orderedFormula,convertFormula,forwardTranslate] using hf
    rw [he,←hcore]
    exact valid_forward_sat w g hg

#print axioms all_native_length
#print axioms poisoned_unsat
#print axioms valid_forward_sat
#print axioms source_none_unsat
#print axioms source_translation_sat
end PaperI.ConventionalDecode
