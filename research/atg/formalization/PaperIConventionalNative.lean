import PaperIConventionalSAT
import PaperIRawSearchDecisionCompiler

/-! Exact physical native input for each actual repository SAT word.
This transfers genuine native first terminal computations with a fixed
polynomial output-length rescaling; it does NOT yet construct a
single-tape source transducer or simulate that native code on PNP.TM. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems
open PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native PaperI.RawSearchDecisionCompiler
set_option maxHeartbeats 600000

def rawTranslate (w : BitString) : Word := (unmark (translate w)).getD []

theorem translate_marker (w : BitString) : mark (rawTranslate w)=translate w := by
  unfold rawTranslate
  cases h:decode w with
  | none => simp only [translate,h,encodeCNF]; rw [←show mark _=(_++[true]) by rfl,unmark_mark];rfl
  | some f => simp only [translate,h,encodeCNF]; rw [←show mark _=(_++[true]) by rfl,unmark_mark];rfl

theorem raw_translate_size (w : BitString) : (rawTranslate w).length≤3*w.length+6 := by
  have he:=congrArg List.length (translate_marker w)
  have hh:=translate_size w
  simp [mark] at he
  omega

theorem raw_translate_sat (w : BitString) :
    SATLanguage (WordCode.code w) ↔ ∃ a:Word,RawParser.verify (mark (rawTranslate w)) (mark a)=true := by
  rw [translate_marker]
  exact translate_sat_exact w

theorem actual_native_frozen_decision (h:NativePolySAT) :
    ∃ E C d, 0<d ∧ parseMarked .decision E=some C ∧
      ∀ w:BitString, ∃ t cs v,
        t≤(3*w.length+8)^d ∧
        firstTerminalRows .decision C (rawTranslate w) t cs ∧
        (cs.getD t (initial .decision (some C) t)).state=(if v then C.q else C.q+1) ∧
        (v=true ↔ SATLanguage (WordCode.code w)) := by
  obtain ⟨E,C,d,hd,hE,h⟩:=h
  refine ⟨E,C,d,hd,hE,?_⟩
  intro w
  obtain ⟨t,cs,v,ht,hf,hstate,hcorrect⟩:=h (rawTranslate w)
  refine ⟨t,cs,v,?_,hf,hstate,hcorrect.trans (raw_translate_sat w).symm⟩
  apply ht.trans
  apply Nat.pow_le_pow_left
  have hh:=raw_translate_size w
  omega

#print axioms translate_marker
#print axioms raw_translate_size
#print axioms raw_translate_sat
#print axioms actual_native_frozen_decision
end PaperI.ConventionalDecode
