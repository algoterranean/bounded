import PaperIConventionalNative
import PNP.Complexity.CleanReductions
import PNP.Intuitionistic.MachineComplexity

/-! Machine-level conventional transfer ledger. The repository's actual
clean transducer closure is used, not posited as a free closure axiom.
Two explicit unproved *machine construction* premises remain: a clean
single-tape transducer for rawTranslate and a polynomial simulation of
native decision computations by the project's single-tape model. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems PNP.Complexity PNP.TM
open PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native PaperI.RawSearchDecisionCompiler

def nativeSATLanguage : Language := fun w=>∃ a:Word,RawParser.verify (mark w) (mark a)=true

def sourceTransducer : Prop := CleanPolyTimeFunction rawTranslate

/-- Exact usual physical model-translation obligation, for the actual
five-work-tape native transition system including all malformed inputs.
This is a premise, not a proven simulation theorem. -/
def singleTapeSimulation : Prop :=
  ∀ (L : Language) (E : Bits) (C : Code) (d:Nat), 0<d →
    parseMarked .decision E=some C →
    (∀ w:Word,∃ (t:Nat) (cs:List PaperI.Native.Config) (v:Bool), t≤(w.length+2)^d ∧
      firstTerminalRows .decision C w t cs ∧
      (cs.getD t (initial .decision (some C) t)).state=(if v then C.q else C.q+1) ∧
      (v=true ↔ L w)) → inP L

theorem native_lang_inP_of_simulation (hs:singleTapeSimulation) (h:NativePolySAT) :
    inP nativeSATLanguage := by
  obtain ⟨E,C,d,hd,hE,hc⟩:=h
  exact hs _ E C d hd hE hc

theorem frozen_language_reduces (h:sourceTransducer) :
    polyReduces MachineComplexity.language nativeSATLanguage := by
  exact ⟨rawTranslate,cleanPolyTimeFunction_polyTimeComputable h,raw_translate_sat⟩

theorem frozen_language_inP (hT:sourceTransducer) (hS:singleTapeSimulation)
    (h:NativePolySAT) : inP MachineComplexity.language :=
  reduces_in_p (frozen_language_reduces hT) (native_lang_inP_of_simulation hS h)

theorem conventional_separation_transfer (hT:sourceTransducer) (hS:singleTapeSimulation)
    (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP) : ¬NativePolySAT :=
  fun h=>hne (npc_in_p_implies_p_eq_np ⟨_,hcomplete,frozen_language_inP hT hS h⟩)

#print axioms native_lang_inP_of_simulation
#print axioms frozen_language_reduces
#print axioms frozen_language_inP
#print axioms conventional_separation_transfer
end PaperI.ConventionalDecode
