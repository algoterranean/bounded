import PaperIICanonicalRecords
/-! Total bounded canonical constructors, independent of any success event.
No huge ordinary power is enumerated: the clock record uses capped values. -/
namespace ATG.PaperII.CanonicalBounded
open PaperI PaperI.Native ATG.PaperII.Loader ATG.PaperII.SourceModel
open ATG.PaperII.CanonicalRecords
abbrev Bits := PaperI.Native.Bits

theorem boundedTime_le (A : Code) (F : Bits) (B : Nat) : boundedTime A F B≤B := by
  unfold boundedTime
  cases h:firstTerminal (step .decision (some A) F) A.q (initial .decision (some A) B) B with
  | none => simp
  | some t => exact ((firstTerminal_exact _ _ _ _ _).mp h).1

theorem clock_size (b t d : Nat) : (clockWord b t d).length=(d+1)*(t+1)+1 := by
  let W:=((List.range (d+1)).map (capped b t)).map (oneHot (t+1))
  have hg:(clockCodec t d).good W:=by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W]
    · intro w hw
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hw
      exact oneHot_length _ _
  change (packClock t d W).length=_
  unfold packClock mark
  rw [List.length_append,(clockCodec t d).encode_size _ hg]
  simp [clockCodec,listCodec_size,bitsCodec]

def traceAt (A : Code) (F : Bits) (B : Nat) := traceWord A F (boundedTime A F B)
def clockAt (A : Code) (F : Bits) (B d : Nat) := clockWord (F.length+2) (boundedTime A F B) d

theorem trace_size (A : Code) (F : Bits) (B : Nat) (hA:Legal .decision A) :
    (traceAt A F B).length≤21*((markedCode .decision A).length+(mark F).length+B+4)^2 := by
  have h:=checked_packed_length_bound (traceWord_valid A F (boundedTime A F B) hA)
  apply Nat.le_trans h
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := boundedTime_le A F B
  omega

theorem clockAt_size (A : Code) (F : Bits) (B d : Nat) :
    (clockAt A F B d).length≤(d+1)*(B+1)+1 := by
  unfold clockAt
  rw [clock_size]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (boundedTime_le A F B) _)) _

theorem boundedTime_unary (A : Code) (F : Bits) (B : Nat) :
    (List.replicate (boundedTime A F B) true).length≤B := by
  simp [boundedTime_le]

/-- The checked packed records plus genuine chronology are selected by one
total bounded standard constructor. Invalid or nonterminating data need not
give valid histories; there is no unbounded search in this definition. -/
theorem canonical_event (A : Code) (F : Bits) (B d t : Nat) (b : Bool)
    (Z : List Config) (W : Nat→Nat) (hA:Legal .decision A)
    (h:Term A F d t Z W) (hB:t≤B)
    (hV:(Z.getD t (initial .decision (some A) t)).state=(if b then A.q else A.q+1)) :
    let t':=boundedTime A F B
    let z:=traceAt A F B
    let w:=clockAt A F B d
    (∃ W,Term A F d t' (records A F t') W) ∧
    checkPackedTrace .decision (markedCode .decision A) (mark F) t' z=true ∧
    checkPackedClock (F.length+2) t' d w=true ∧
    ((records A F t').getD t' (initial .decision (some A) t')).state=(if b then A.q else A.q+1) := by
  obtain ⟨ht,hZ,hz,hw⟩:=canonical_extract A F B d t Z W hA h hB
  dsimp only [traceAt,clockAt]
  refine ⟨?_,hz,hw,?_⟩
  · rw [ht,←ht,hZ,ht]
    exact ⟨W,h⟩
  · rw [hZ,ht]
    exact hV

#print axioms boundedTime_le
#print axioms clock_size
#print axioms trace_size
#print axioms clockAt_size
#print axioms boundedTime_unary
#print axioms canonical_event
end ATG.PaperII.CanonicalBounded
