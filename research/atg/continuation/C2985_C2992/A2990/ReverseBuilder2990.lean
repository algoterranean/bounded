import Reverse2974
import Frame2982
namespace A2990
open A2966 A2982 A2974 PNP.TM PaperI.Native
open ATG.PaperII (Word)
open ATG.PaperII
open ATG.PaperII.Loader ATG.PaperII.ConventionalNativeController
open ATG.PaperII.CanonicalRecords ATG.PaperII.StandardNativeDecision
open ATG.PaperII.CanonicalBounded
open ATG.PaperII.ConePack

structure NativeReply where
  elapsed : Nat
  degree : Nat
  yes : Bool
  trace : Word
  clock : Word
  assignment : Word

def replyWord (r:NativeReply):Word :=
  encode [unaryBits r.elapsed,unaryBits r.degree,[r.yes],r.trace,r.clock,r.assignment]

def revCode (E:Word):Word:=
  match parse E with
  | some ⟨_,M⟩=>markedCode .decision (PCMDecisionFull.code (spec M))
  | none=>[]

def build {n:Nat}(M:TM n)(F:Word)(c:OrdinaryCert):NativeReply:=
  let A:=PCMDecisionFull.code (spec M)
  let B:=3*F.length+3+2*c.elapsed
  let j:=boundedTime A F B
  ⟨j,c.degree+3,c.yes,traceWord A F j,clockWord (F.length+2) j (c.degree+3),c.assignment⟩

def convert (E F u challenge z:Word):Word :=
  if checkWordQ E F u challenge z then
    match parse E,unmark F,parseCert z with
    | some ⟨_,M⟩,some raw,some c=>replyWord (build M raw c)
    | _,_,_=>[]
  else []

theorem source_halt {n:Nat}(M:TM n)(F:Word)(t:Nat)(b:Bool)(h:firstSigned M (initConfig M F) b t):
    (steps M (initConfig M F) t).state=.halted (if b then .accept else .reject):=by
  have h':=h.2
  cases b <;> cases hh:(steps M (initConfig M F) t).state <;> simp_all [MachineState.isAccept,MachineState.isReject]
  all_goals rename_i h; cases h <;> simp_all [MachineState.isAccept,MachineState.isReject]

theorem build_exact {n:Nat}(M:TM n)(F challenge:Word)(c:OrdinaryCert)
    (h:checkOrdinaryQ (serialize M) (mark F) (degreeWord c.degree) challenge c=true):
    let A:=PCMDecisionFull.code (spec M)
    let r:=build M F c
    0<r.elapsed ∧ r.elapsed≤3*F.length+3+2*c.elapsed ∧
      r.degree=c.degree+3 ∧ r.yes=c.yes ∧
      checkPackedTrace .decision (markedCode .decision A) (mark F) r.elapsed r.trace=true ∧
      checkPackedClock (F.length+2) r.elapsed r.degree r.clock=true ∧
      firstTerminalRows .decision A F r.elapsed (records A F r.elapsed) ∧
      lastState A F r.elapsed=(if r.yes then A.q else A.q+1) ∧
      (if r.yes then RawParser.verify (mark F) r.assignment else !RawParser.verify (mark F) challenge)=true := by
  have hc:=(checkOrdinaryQ_exact M F challenge c).mp h
  have hs:=source_halt M F c.elapsed c.yes hc.2.2.2.1
  have hcap:=packedClock_sound (by omega) hc.1 hc.2.2.2.2.1
  have hv:=hc.2.2.2.2.2
  obtain ⟨j,hpos,hj,htrace,hclock,hfirst,hstate,hV⟩:=
    reverse_actual_records M F challenge c.assignment c.elapsed c.degree c.yes hs hc.2.1 hcap hv
  let A:=PCMDecisionFull.code (spec M)
  let B:=3*F.length+3+2*c.elapsed
  have hT:∃ W,Term A F (c.degree+3) j (records A F j) W:=
    (term_clock_exact A F _ _ _).mpr ⟨by omega,hfirst,packedClock_sound (by omega) hpos hclock⟩
  obtain ⟨W,hW⟩:=hT
  have ht:boundedTime A F B=j:=boundedTime_exact A F B _ j _ W (PCMDecisionFull.code_legal _) hW hj
  change 0<(build M F c).elapsed ∧ _
  simp only [build]
  change 0<boundedTime A F B ∧ _
  rw [ht]
  exact ⟨hpos,hj,trivial,trivial,htrace,hclock,hfirst,hstate,hV⟩

theorem convert_exact {n:Nat}(M:TM n)(F challenge:Word)(c:OrdinaryCert)
    (h:checkOrdinaryQ (serialize M) (mark F) (degreeWord c.degree) challenge c=true):
    convert (serialize M) (mark F) (degreeWord c.degree) challenge (certWord c)=replyWord (build M F c):=by
  simp [convert,check_word_roundtrip,h,serialize_parse,unmark_mark,cert_roundtrip]
#print axioms source_halt
#print axioms build_exact
#print axioms convert_exact
end A2990
