import PaperIIPCMCheckedRowsExact
set_option maxHeartbeats 1200000
namespace ATG.PaperII.PCMTerminalExact
open PaperI.Native PCMNativeCert PCMCheckedRowsExact

/-- Exact additional conditions after the old supplied trace checker,
retaining the actual clock rectangle and literal unary guards. -/
def lastConfig (k:Kind) (c:Cert) (C:Code) (Z:List Config):Config :=
  Z.getD (tau c) (initial k (some C) (tau c))

def TerminalCond (k:Kind) (F:Word) (c:Cert) (C:Code) (Z:List Config):Prop :=
  unary c.time=true ∧ unary c.degree=true ∧
  ClockRecord.check (F.length+1) (tau c) (deg c) c.clock=true ∧
  (∀ i<tau c,(Z.getD i (initial k (some C) (tau c))).state<C.q) ∧
  ((lastConfig k c C Z).state=C.q ∨ (lastConfig k c C Z).state=C.q+1)

theorem terminal_result_iff (k:Kind) (E F:Word) (c:Cert) (C C':Code) (Z:List Config) (last:Config)
    (hr:checkedRows k E F c=some (C,Z)):
    terminal k E F c=some (C',last) ↔
      TerminalCond k F c C Z ∧ C'=C ∧ last=lastConfig k c C Z := by
  unfold terminal
  rw [hr]
  simp [Bind.bind,Option.bind,TerminalCond,lastConfig,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,and_assoc]
  intros
  constructor
  · rintro ⟨h1,h2⟩;exact ⟨h1.symm,h2.symm⟩
  · rintro ⟨h1,h2⟩;exact ⟨h1.symm,h2.symm⟩

theorem terminal_exact (k:Kind) (E F:Word) (c:Cert) (C:Code) (last:Config):
    terminal k E F c=some (C,last) ↔
      ∃ Z,checkedRows k E F c=some (C,Z) ∧ TerminalCond k F c C Z ∧ last=lastConfig k c C Z := by
  constructor
  · intro h
    cases hr:checkedRows k E F c with
    | none=>simp [terminal,hr,Bind.bind,Option.bind] at h
    | some p=>
      obtain ⟨C',Z⟩:=p
      obtain ⟨hc,he,hl⟩:=(terminal_result_iff _ _ _ _ _ _ _ _ hr).mp h
      subst C'
      exact ⟨Z,rfl,hc,hl⟩
  · rintro ⟨Z,hr,hc,hl⟩
    exact (terminal_result_iff _ _ _ _ _ _ _ _ hr).mpr ⟨hc,rfl,hl⟩

theorem terminal_some_iff (k:Kind) (E F:Word) (c:Cert):
    (terminal k E F c).isSome=true ↔
      ∃ C Z,checkedRows k E F c=some (C,Z) ∧ TerminalCond k F c C Z := by
  constructor
  · intro h
    obtain ⟨p,hp⟩:=Option.isSome_iff_exists.mp h
    obtain ⟨C,last⟩:=p
    obtain ⟨Z,hr,hc,_⟩:=(terminal_exact _ _ _ _ _ _).mp hp
    exact ⟨C,Z,hr,hc⟩
  · rintro ⟨C,Z,hr,hc⟩
    exact Option.isSome_iff_exists.mpr ⟨(C,lastConfig k c C Z),
      (terminal_exact _ _ _ _ _ _).mpr ⟨Z,hr,hc,rfl⟩⟩

/-- Fixed legal code, marked input and actual unpacked trace: exact
original terminal acceptance requires all original rank, decoded
chronology, clock and first-terminal checks. -/
theorem terminal_some_data_iff (k:Kind) (E F:Word) (c:Cert) (C:Code) (raw:Word)
    (R:List Word) (W:List WireRow)
    (hp:parseMarked k E=some C) (hf:unmark F=some raw)
    (hu:unpackTrace k C.q raw.length (tau c) c.trace=some (R,W)):
    (terminal k E F c).isSome=true ↔
      checkRank C.q R=true ∧ ∃ Z,decodeList (decodeWire k C.q raw.length (tau c)) W=some Z ∧
      RowsSem k (some C) raw (tau c) Z ∧ TerminalCond k F c C Z := by
  rw [terminal_some_iff]
  constructor
  · rintro ⟨C',Z,hr,hc⟩
    have hp':parseMarked k E=some C':=(checkedRows_sound hr).1
    have he:C'=C:=Option.some.inj (hp'.symm.trans hp)
    subst C'
    obtain ⟨hR,hZ,hRows⟩:=(checkedRows_data_iff _ _ _ _ _ _ _ _ _ hp hf hu).mp hr
    exact ⟨hR,Z,hZ,hRows,hc⟩
  · rintro ⟨hR,Z,hZ,hRows,hc⟩
    exact ⟨C,Z,(checkedRows_data_iff _ _ _ _ _ _ _ _ _ hp hf hu).mpr ⟨hR,hZ,hRows⟩,hc⟩

theorem terminal_returned_data_iff (k:Kind) (E F:Word) (c:Cert) (C:Code) (raw:Word)
    (R:List Word) (W:List WireRow) (last:Config)
    (hp:parseMarked k E=some C) (hf:unmark F=some raw)
    (hu:unpackTrace k C.q raw.length (tau c) c.trace=some (R,W)):
    terminal k E F c=some (C,last) ↔
      checkRank C.q R=true ∧ ∃ Z,decodeList (decodeWire k C.q raw.length (tau c)) W=some Z ∧
      RowsSem k (some C) raw (tau c) Z ∧ TerminalCond k F c C Z ∧ last=lastConfig k c C Z := by
  rw [terminal_exact]
  constructor
  · rintro ⟨Z,hr,hc,hl⟩
    obtain ⟨hR,hZ,hRows⟩:=(checkedRows_data_iff _ _ _ _ _ _ _ _ _ hp hf hu).mp hr
    exact ⟨hR,Z,hZ,hRows,hc,hl⟩
  · rintro ⟨hR,Z,hZ,hRows,hc,hl⟩
    exact ⟨Z,(checkedRows_data_iff _ _ _ _ _ _ _ _ _ hp hf hu).mpr ⟨hR,hZ,hRows⟩,hc,hl⟩

theorem terminal_returned_actual {k E F c C last raw}
    (h:terminal k E F c=some (C,last)) (hf:unmark F=some raw):
    last=lastConfig k c C (makeChain (step k (some C) raw) (initial k (some C) (tau c)) (tau c)) := by
  obtain ⟨Z,hr,_,hl⟩:=(terminal_exact _ _ _ _ _ _).mp h
  rw [hl,checkedRows_actual hr hf]

theorem terminal_bad_rows (k:Kind) (E F:Word) (c:Cert)
    (hr:checkedRows k E F c=none):terminal k E F c=none := by simp [terminal,hr,Bind.bind,Option.bind]

theorem terminal_clock_base (F raw:Word) (hf:unmark F=some raw):F.length+1=raw.length+2 := by
  rw [unmark_exact hf]
  simp [mark]

end ATG.PaperII.PCMTerminalExact

#print axioms ATG.PaperII.PCMTerminalExact.terminal_result_iff
#print axioms ATG.PaperII.PCMTerminalExact.terminal_exact
#print axioms ATG.PaperII.PCMTerminalExact.terminal_some_iff
#print axioms ATG.PaperII.PCMTerminalExact.terminal_some_data_iff
#print axioms ATG.PaperII.PCMTerminalExact.terminal_returned_data_iff
#print axioms ATG.PaperII.PCMTerminalExact.terminal_returned_actual
#print axioms ATG.PaperII.PCMTerminalExact.terminal_bad_rows
#print axioms ATG.PaperII.PCMTerminalExact.terminal_clock_base
