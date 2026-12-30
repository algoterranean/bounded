import Code2966
import Trace2966
import Online2958
namespace A2966
open PNP.TM PaperI.Native ATG.PaperII.Loader
open ATG.PaperII (Word)
open A2958

def unaryBits (d:Nat):Word := List.replicate d true
def degreeWord (d:Nat):Word := mark (unaryBits d)

structure OrdinaryCert where
  elapsed : Nat
  degree : Nat
  yes : Bool
  rows : List Wire
  clock : Word
  assignment : Word

def validSign (Fm challenge : Word) (c:OrdinaryCert):Bool :=
  if c.yes then ATG.PaperII.RawParser.verify Fm c.assignment
  else !ATG.PaperII.RawParser.verify Fm challenge

/-- Original full rectangle clock and original native Val. The ordinary
history is genuine explicit zipper rows checked against the parsed TM. -/
def checkOrdinaryQ (E Fm u challenge:Word) (c:OrdinaryCert):Bool :=
  match parse E,unmark Fm with
  | some ⟨_,M⟩,some F=>
    decide (c.elapsed>0 ∧ c.degree>0 ∧ u=degreeWord c.degree) &&
    checkHistory M F c.elapsed c.yes c.rows &&
    checkPackedClock (F.length+2) c.elapsed c.degree c.clock &&
    validSign Fm challenge c
  | _,_=>false

theorem checkOrdinaryQ_exact {n:Nat} (M:TM n) (F challenge:Word) (c:OrdinaryCert) :
    checkOrdinaryQ (serialize M) (mark F) (degreeWord c.degree) challenge c=true ↔
     c.elapsed>0 ∧ c.degree>0 ∧
     c.rows=traceRows M (initConfig M F) c.elapsed ∧
     firstSigned M (initConfig M F) c.yes c.elapsed ∧
     checkPackedClock (F.length+2) c.elapsed c.degree c.clock=true ∧
     validSign (mark F) challenge c=true := by
  simp [checkOrdinaryQ,serialize_parse,unmark_mark,checkHistory_exact,Bool.and_eq_true,and_assoc]

theorem actual_first_exists {n:Nat} (M:TM n) (F:Word) (k:Nat) (yes:Bool)
    (h:(steps M (initConfig M F) k).state=.halted (if yes then .accept else .reject)) :
    ∃ t,0<t∧t≤k∧firstSigned M (initConfig M F) yes t := by
  let out:=(steps M (initConfig M F) k).tape
  have he:steps M (initConfig M F) k=⟨.halted (if yes then .accept else .reject),out⟩:=by
    cases hh:steps M (initConfig M F) k
    simp_all [out]
  obtain ⟨j,hj,hr,ht⟩:=first_halt_within M (initTape F) (if yes then .accept else .reject) he
  refine ⟨j+1,by omega,hj,⟨?_,?_⟩⟩
  · intro i hi
    obtain ⟨q,hq⟩:=hr i (by omega)
    change (steps M ⟨.running M.start,initTape F⟩ i).state.isHalted=false
    rw [hq];rfl
  · change (if yes then (steps M ⟨.running M.start,initTape F⟩ (j+1)).state.isAccept
      else (steps M ⟨.running M.start,initTape F⟩ (j+1)).state.isReject)=true
    rw [ht]
    cases yes <;> rfl

/-- Whenever genuine ordinary actual terminal and positive/negative
challenge safety are known, the exact record (not just verdict) exists. -/
theorem ordinary_packet_exists {n:Nat} (M:TM n) (F challenge assignment:Word)
    (t d:Nat) (yes:Bool) (ht:0<t) (hd:0<d) (hcap:t≤(F.length+2)^d)
    (hs:firstSigned M (initConfig M F) yes t)
    (hv:(if yes then ATG.PaperII.RawParser.verify (mark F) assignment
      else !ATG.PaperII.RawParser.verify (mark F) challenge)=true) :
    ∃ c:OrdinaryCert,c.elapsed=t ∧ c.degree=d ∧ c.yes=yes ∧
      checkOrdinaryQ (serialize M) (mark F) (degreeWord d) challenge c=true := by
  obtain ⟨W,hW⟩:=packedClock_exists (b:=F.length+2) (τ:=t) (d:=d) (by omega) ht hcap
  let c:OrdinaryCert:=⟨t,d,yes,traceRows M (initConfig M F) t,W,assignment⟩
  exact ⟨c,rfl,rfl,rfl,(checkOrdinaryQ_exact M F challenge c).mpr ⟨ht,hd,rfl,hs,hW,hv⟩⟩

#print axioms checkOrdinaryQ_exact
#print axioms actual_first_exists
#print axioms ordinary_packet_exists
end A2966
