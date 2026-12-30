import NativeFields2998
import ArchiveFrame2974
namespace A2998
open A2966 A2990 A2974
open ATG.PaperII (Word)
open ATG.PaperII.ConePack
open PaperI.Native
open ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.Loader

def parseReply (z:Word):Option NativeReply :=
  match decode z with
  | some [t,d,[b],r,k,a] =>
    if t.all id && d.all id then some ⟨t.length,d.length,b,r,k,a⟩ else none
  | _=>none

theorem reply_roundtrip (r:NativeReply):parseReply (replyWord r)=some r:=by
  cases r
  simp [parseReply,replyWord,decode_complete,unaryBits]

/-- Exact six-field explicit packed interface, same original old history/
clock/Val components, legal marker & same positive unary degree. -/
def nativeQ (E F u challenge z:Word):Bool:=
  match parseReply z with
  | none=>false
  | some r=>decide (u=degreeWord r.degree) && signedNative E F challenge r

theorem nativeQ_roundtrip (E F challenge:Word)(r:NativeReply):
    nativeQ E F (degreeWord r.degree) challenge (replyWord r)=signedNative E F challenge r:=by
  simp [nativeQ,reply_roundtrip]

theorem nativeQ_sound (E F u challenge z:Word)(h:nativeQ E F u challenge z=true):
    ∃ r A raw,parseReply z=some r∧u=degreeWord r.degree∧
      parseMarked .decision E=some A∧unmark F=some raw∧
      NativeVerdict A r.degree raw r.elapsed r.trace r.clock r.yes∧
      (if r.yes then ATG.PaperII.RawParser.verify F r.assignment else !ATG.PaperII.RawParser.verify F challenge)=true:=by
  unfold nativeQ at h
  cases hr:parseReply z with
  | none=>simp [hr] at h
  | some r=>
    rw [hr] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨A,raw,ha,hf,hV,hv⟩:=signedNative_sound E F challenge r h.2
    exact ⟨r,A,raw,rfl,h.1,ha,hf,hV,hv⟩

theorem nativeQ_complete (A:Code)(F challenge:Word)(r:NativeReply)
    (ha:parseMarked .decision (markedCode .decision A)=some A)
    (h:NativeVerdict A r.degree F r.elapsed r.trace r.clock r.yes)
    (hv:(if r.yes then ATG.PaperII.RawParser.verify (mark F) r.assignment
      else !ATG.PaperII.RawParser.verify (mark F) challenge)=true):
    nativeQ (markedCode .decision A) (mark F) (degreeWord r.degree) challenge (replyWord r)=true:=by
  rw [nativeQ_roundtrip]
  exact signedNative_complete A F challenge r ha h hv

#print axioms reply_roundtrip
#print axioms nativeQ_roundtrip
#print axioms nativeQ_sound
#print axioms nativeQ_complete
end A2998
