import PaperIIPCMSizeSynthesis
namespace R2785
open PaperI.Native ATG.PaperII PCMNativeCert PCMCheckerWord

/-- An actual first-terminal record, of either sign and even for a
variable code E, can be recapped at ANY new sufficient unary degree.
The original decision machine and its actual history remain unchanged. -/
theorem recap_decision {E F : Word} {c : Cert} {b : Bool} {d : Nat}
    (h : decision E F c = some b) (hd : 0<d)
    (ht : tau c ≤ 2^d) :
    ∃ c' : Cert, tau c' = tau c ∧ deg c' = d ∧ decision E F c' = some b := by
  obtain ⟨C,raw,Z,hE,hF,hZ,_,_,hs⟩ := decision_sound h
  have hbound : tau c ≤ (raw.length+2)^d :=
    Nat.le_trans ht (Nat.pow_le_pow_left (by omega) d)
  obtain ⟨c',ht',hd',htm⟩ := make_terminal_cert hE hZ hd hbound
  refine ⟨c',ht',hd',?_⟩
  rw [unmark_exact hF]
  unfold decision
  rw [htm]
  change some ((Z.getD (tau c) (initial .decision (some C) (tau c))).state == C.q) = some b
  rw [hs]
  cases b <;> simp

/-- At the common unary degree, literal marker length d and cropped
first elapsed tau account for the physical row/clock budget. -/
def canonicalDec (C : Code) (raw : Word) (Z : List Config) (t d : Nat) : Cert :=
  ⟨List.replicate t true,List.replicate d true,
    packTrace .decision C.q raw.length t (rankRows C.q)
      (Z.map (encodeWire .decision C.q raw.length t)),
    ClockRecord.rectangle (raw.length+2) t d⟩

theorem canonicalDec_size {E raw : Word} {C : Code} {Z : List Config} {t d : Nat}
    (he : parseMarked .decision E = some C)
    (hz : RowsSem .decision (some C) raw t Z) :
    (encodeCert (canonicalDec C raw Z t d)).length ≤
    2*(t+d+21*(E.length+(mark raw).length+t+4)^2+
      (2*((d+1)*(t+1))+2*(d+1)+1))+9 := by
  have hcheck := (checkRows_exact _ _ _ _ _).mpr hz
  have hpack := checked_packed_roundtrip_valid he hcheck
  have hbound := checked_packed_length_bound hpack
  rw [ATG.PaperII.PCMSizeSynthesis.encodeCert_length]
  simp only [canonicalDec,List.length_replicate,
    ATG.PaperII.PCMSizeSynthesis.rect_encoded_length]
  omega

#print axioms recap_decision
#print axioms canonicalDec_size
end R2785
