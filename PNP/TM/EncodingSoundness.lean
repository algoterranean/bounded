import PNP.TM.Encoding

/-! Successful primitive decodings reconstruct their numeric codes. These
converses rule out alternate, shorter descriptions of a parsed transition. -/

namespace PNP.TM.Encoding

theorem decodeSymbol_encode {code : Nat} {s : Symbol}
    (h : decodeSymbol code = some s) : encodeSymbol s = code := by
  unfold decodeSymbol at h
  split at h <;> cases h <;> rfl

theorem decodeDir_encode {code : Nat} {d : Direction}
    (h : decodeDir code = some d) : encodeDir d = code := by
  unfold decodeDir at h
  split at h <;> cases h <;> rfl

theorem decodeMachineState_encode {n code : Nat} {s : MachineState n}
    (h : decodeMachineState n code = some s) : encodeMachineState s = code := by
  unfold decodeMachineState at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; simp only [encodeMachineState]; omega
    · split at h
      · cases h; simp only [encodeMachineState]; omega
      · contradiction

theorem decodeTransition_encode {n code : Nat} {tr : Transition n}
    (h : decodeTransition n code = some tr) : encodeTransition tr = code := by
  simp only [decodeTransition] at h
  split at h
  next move write state hm hw hs =>
    cases h
    have hm := decodeDir_encode hm
    have hw := decodeSymbol_encode hw
    have hs := decodeMachineState_encode hs
    simp only [encodeTransition]
    omega
  next => contradiction

end PNP.TM.Encoding
