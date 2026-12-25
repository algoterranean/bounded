import PaperIMFVStandardValue
import PaperIMFVTerminalModel

/-! Precise standard native solver obligation for the literal ordinary
MFV terminal sentence. Valid input, marker handling, existential array
positivity and actual clock/terminal records are discharged exactly.
The remaining native machine execution bound is not assumed proved. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.CanonicalStrings PaperI.Native PaperI.NativeFormula PaperI.StandardClocked
open PaperI.StandardUDec PaperI.ActualDecisionSyntax PaperI.AdviceTheory PaperI.TerminalFormula PaperI.AdviceGrant
open ATG.GuardedSubpowerDiagonal
noncomputable section
set_option maxHeartbeats 1800000

theorem validMFV_marked (F : Bits) (a : Nat) (hV:ValidAt a F) :
    ∃ raw : Bits,F=mark raw := by
  have hL:F.length=3*a+2 := hV.2.1
  have hm:bitAt F (3*a+1) := hV.2.2.1
  obtain ⟨raw,hr,_⟩:=marker_from_bits (n:=3*a+1) (by omega) hm
  exact ⟨raw,hr⟩

def NativeClockMFV : Prop :=
  ∃ E : stdCanonical.Str,∃ C : Code,∃ d : Nat,
    parseMarked .decision E.val=some C ∧ 0<d∧
      ∀ raw : Bits,∀ a : Nat,ValidAt a (mark raw)→
        ∃ v : Bool,∃ t cs,firstTerminalRows .decision C raw t cs ∧
          (cs.getD t (initial .decision (some C) t)).state=(if v then C.q else C.q+1)∧
          t≤(raw.length+2)^d∧(v=true↔heapValue a (mark raw) 1=true)

theorem standard_MFVTDec_native (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s MFVTDec↔NativeClockMFV := by
  rw [MFVTDec_sem]
  constructor
  · rintro ⟨E,d,hd,hE,h⟩
    obtain ⟨C,hC⟩:=std_code_legal hE
    refine ⟨E,C,d,hC,hd,?_⟩
    intro raw a hV
    let V:stdCanonical.Str:=⟨mark raw,marked_canon raw⟩
    have hV':ValidMFVI stdCanonical V := (standard_valid_mfv V).mpr ⟨a,hV⟩
    rcases h V hV' with ⟨hY,hP⟩|⟨hN,hP⟩
    · obtain ⟨t,cs,hf,hv,ht⟩:=(std_clocked_terminal_exact hC (V:=V) rfl d true).mp hY
      exact ⟨true,t,cs,hf,hv,ht,by simp [(standard_pos_mfv V a hV).mp hP,V]⟩
    · obtain ⟨t,cs,hf,hv,ht⟩:=(std_clocked_terminal_exact hC (V:=V) rfl d false).mp hN
      exact ⟨false,t,cs,hf,hv,ht,by simp [show heapValue a (mark raw) 1≠true from fun h=>hP ((standard_pos_mfv V a hV).mpr h)]⟩
  · rintro ⟨E,C,d,hC,hd,h⟩
    refine ⟨E,d,hd,std_legal_code hC,?_⟩
    intro V hV
    obtain ⟨a,ha⟩:=(standard_valid_mfv V).mp hV
    obtain ⟨raw,hr⟩:=validMFV_marked _ _ ha
    obtain ⟨v,t,cs,hf,hv,ht,hP⟩:=h raw a (by rwa [←hr])
    have ht':=(std_clocked_terminal_exact hC hr d v).mpr ⟨t,cs,hf,hv,ht⟩
    cases v
    · exact Or.inr ⟨ht',fun hs=>Bool.false_ne_true (hP.mpr (by simpa [←hr] using (standard_pos_mfv V a ha).mp hs))⟩
    · exact Or.inl ⟨ht',(standard_pos_mfv V a ha).mpr (by simpa [←hr] using hP.mp rfl)⟩

theorem standard_MFV_both_of_native (h : NativeClockMFV) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s MFVTDec∧Holds stdCanonical n s MFVUDec :=
  ⟨(standard_MFVTDec_native n s).mpr h,MFVTDec_implies_UDec _ n s ((standard_MFVTDec_native n s).mpr h)⟩

theorem MFV_independent_of_native (p : Nat) [Fact p.Prime] (h:NativeClockMFV) :
    (¬Provable (theory p subpowerGuards) MFVTDec∧¬Provable (theory p subpowerGuards) (.not MFVTDec))∧
    (¬Provable (theory p subpowerGuards) MFVUDec∧¬Provable (theory p subpowerGuards) (.not MFVUDec)) := by
  have hh:=actual_mfv_every_prime_nonproof p
  have hs:=std_satisfies_theory p (Fact.out : Nat.Prime p).pos subpowerGuards
  let n:NEnv stdCanonical:=fun _=>stdCanonical.zero
  let s:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
  have hP:=standard_MFV_both_of_native h n s
  exact ⟨⟨hh.2,fun d=>theorem_sound d _ hs n s hP.1⟩,⟨hh.1,fun d=>theorem_sound d _ hs n s hP.2⟩⟩

#print axioms validMFV_marked
#print axioms standard_MFVTDec_native
#print axioms standard_MFV_both_of_native
#print axioms MFV_independent_of_native
end
end PaperI.MFV
