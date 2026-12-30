import PaperIIPCMSizeSynthesis

namespace G2780
open PaperI.Native ATG.PaperII ATG.PaperII.PCMNativeCert
open ATG.PaperII.PCMCheckerWord

/-- Actual historical marked input/output. Degree externally supplied as
physical unary length. No test of existence of a good record. -/
def goodSearch (E F : Word) (d : Nat) (record : Word) : Bool :=
  match decodeCert record with
  | none => false
  | some c =>
    if deg c != d then false else
    match search E F c with
    | none => false
    | some a => RawParser.verify F a

theorem goodSearch_sound {E F d record} (h : goodSearch E F d record = true) :
    ∃ c C raw Z a, decodeCert record = some c ∧
      parseMarked .search E = some C ∧ unmark F = some raw ∧
      firstTerminalRows .search C raw (tau c) Z ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).state = C.q ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).output = a ∧
      RawParser.verify F a = true ∧ deg c = d ∧ 0 < d ∧
      tau c ≤ (raw.length+2)^d := by
  unfold goodSearch at h
  cases hc : decodeCert record with
  | none => simp [hc] at h
  | some c =>
    by_cases hd : deg c = d
    · cases hs : search E F c with
      | none => simp [hc,hd,hs] at h
      | some a =>
        simp [hc,hd,hs] at h
        obtain ⟨C,raw,Z,hC,hF,hrows,hdeg,hclock,hstate,hout⟩ := search_sound hs
        exact ⟨c,C,raw,Z,a,rfl,hC,hF,hrows,hstate,hout,h,hd,hd ▸ hdeg,hd ▸ hclock⟩
    · simp [hc,hd] at h

theorem goodSearch_complete {E raw : Word} {C : Code} {Z : List Config}
    {t d : Nat} (he : parseMarked .search E = some C)
    (hz : firstTerminalRows .search C raw t Z) (hd : 0 < d)
    (hclock : t ≤ (raw.length+2)^d)
    (hstate : (Z.getD t (initial .search (some C) t)).state = C.q)
    (hval : RawParser.verify (mark raw) ((Z.getD t (initial .search (some C) t)).output) = true) :
    ∃ w, goodSearch E (mark raw) d w = true := by
  obtain ⟨c,ht,hdeg,hterm⟩ := make_terminal_cert he hz hd hclock
  let a := (Z.getD t (initial .search (some C) t)).output
  have hs : search E (mark raw) c = some a := by
    simpa [search,hterm,a,Bind.bind,Option.bind] using hstate
  refine ⟨encodeCert c,?_⟩
  simpa [goodSearch,decodeCert_complete,hdeg,hs,a] using hval

def canonicalCert (C : Code) (raw : Word) (Z : List Config) (t d : Nat) : Cert :=
  ⟨List.replicate t true,List.replicate d true,
    packTrace .search C.q raw.length t (rankRows C.q)
      (Z.map (encodeWire .search C.q raw.length t)),
    ClockRecord.rectangle (raw.length+2) t d⟩

theorem canonicalCert_size {E raw : Word} {C : Code} {Z : List Config}
    {t d : Nat} (he : parseMarked .search E = some C)
    (hz : RowsSem .search (some C) raw t Z) :
    (encodeCert (canonicalCert C raw Z t d)).length ≤
    2*(t+d+21*(E.length+(mark raw).length+t+4)^2+
      (2*((d+1)*(t+1))+2*(d+1)+1))+9 := by
  have hcheck := (checkRows_exact _ _ _ _ _).mpr hz
  have hpack := checked_packed_roundtrip_valid he hcheck
  have hbound := checked_packed_length_bound hpack
  rw [ATG.PaperII.PCMSizeSynthesis.encodeCert_length]
  simp only [canonicalCert,List.length_replicate,
    ATG.PaperII.PCMSizeSynthesis.rect_encoded_length]
  omega

#print axioms goodSearch_sound
#print axioms goodSearch_complete
#print axioms canonicalCert_size
end G2780
