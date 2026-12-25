import PaperIIPCMFirstClockFront
import PaperIIPCMParamTable
import PaperIIPCMFlagsExact
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMFirstClockFull
open PaperI.Native PCMKernelClosure PCMFirstClockFront
open PCMFullClockFront (degreeWord degreeWord_rep suppliedClock supplied_fields)
open PCMRecordHeadStep (predWord predWord_rep predWord_tail)
open PCMParamFinishCore (paramTable)
open PCMTablesUnaryGrow (unary)

def boundInput (w:Word):Word := pairRaw w (predWord (degreeWord w))
theorem boundInput_rep : WRep boundInput :=
  PCMPairFull.pair _ _ PCMIdentity.identity_rep
    (PCMWordCompFull.wordComp predWord degreeWord predWord_rep degreeWord_rep)

def flags (w:Word):Word := paramTable (fun w=>asBit (indexed w)) (boundInput w)
theorem flags_rep : WRep flags :=by
  have hF:=PCMBoolWordFull.boolWord indexed indexed_rep
  exact PCMWordCompFull.wordComp _ boundInput (PCMParamTable.table _ hF) boundInput_rep

def allIndexed (w:Word):Bool := PCMFlagsFull.allTrue (flags w)
theorem allIndexed_rep : BRep allIndexed :=
  PCMBooleanComp.boolComp PCMFlagsFull.allTrue flags PCMFlagsFull.all_rep flags_rep

def check (w:Word):Bool :=front w && allIndexed w
theorem check_rep : BRep check :=
  PCMConjunctionFull.conjunction _ _ front_rep allIndexed_rep

theorem flags_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert) (hd:0<PCMNativeCert.deg c):
    flags (suppliedClock r F c)=
      ConePack.encode ((List.range (PCMNativeCert.deg c)).map
        (fun i=>asBit (indexed (pairRaw (suppliedClock r F c) (unary i))))) :=by
  obtain ⟨hc,ht,hD,hcl,he,hb,hcap⟩:=supplied_fields r F c
  have hd':(predWord (degreeWord (suppliedClock r F c))).length+1=PCMNativeCert.deg c:=by
    rw [hD,predWord_tail,List.length_tail]
    have hlen:0<c.degree.length:=hd
    unfold PCMNativeCert.deg
    omega
  unfold flags paramTable boundInput
  rw [left_pair,right_pair,hd']

theorem allIndexed_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert) (hd:0<PCMNativeCert.deg c):
    allIndexed (suppliedClock r F c)=true ↔
      ∀ i<PCMNativeCert.deg c,indexed (pairRaw (suppliedClock r F c) (unary i))=true :=by
  rw [allIndexed,flags_exact r F c hd,PCMFlagsExact.all_encoded]
  constructor
  · intro h i hi
    have hmem:asBit (indexed (pairRaw (suppliedClock r F c) (unary i)))∈
        (List.range (PCMNativeCert.deg c)).map (fun j=>asBit (indexed (pairRaw (suppliedClock r F c) (unary j)))):=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    simpa [asBit] using h _ hmem
  · intro h a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    simp [asBit,h i (List.mem_range.mp hi)]

/-- Complete actual native first-terminal clock validation. All rows
are selected from the supplied list at successive actual indices,
and their capped recurrences executed by the genuine native map.
No variable exponent expansion, ordinary fixed external clock,
or hidden oracle for numeric acceptance. -/
theorem check_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert):
    check (suppliedClock r F c)=true ↔
      PCMNativeCert.unary c.time=true ∧ PCMNativeCert.unary c.degree=true ∧
      ClockRecord.check (PCMClocked.base F) (PCMNativeCert.tau c) (PCMNativeCert.deg c) c.clock=true :=by
  rw [check,Bool.and_eq_true,firstClock_indexed]
  constructor
  · rintro ⟨hf,ha⟩
    have hm:metadata (suppliedClock r F c)=true:=(Bool.and_eq_true_iff.mp hf).1
    have hd:0<PCMNativeCert.deg c:=((metadata_exact r F c).mp hm).2.2.1
    exact ⟨hf,(allIndexed_exact r F c hd).mp ha⟩
  · rintro ⟨hf,ha⟩
    have hm:metadata (suppliedClock r F c)=true:=(Bool.and_eq_true_iff.mp hf).1
    have hd:0<PCMNativeCert.deg c:=((metadata_exact r F c).mp hm).2.2.1
    exact ⟨hf,(allIndexed_exact r F c hd).mpr ha⟩

#print axioms check_rep
#print axioms flags_exact
#print axioms allIndexed_exact
#print axioms check_exact
end ATG.PaperII.PCMFirstClockFull
