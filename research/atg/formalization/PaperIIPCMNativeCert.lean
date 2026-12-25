import PaperI
import PaperII

/-! Literal supplied bounded-clock native terminal records for the PCM
checker. Both positive and negative decisions are admitted only at an
actual first terminal row. Time is represented by literal unary length;
large binary time values never cause work before length validation.
The variable degree is likewise supplied as unary length, with the
actual capped rectangle rather than expansion of b^d. -/
namespace ATG.PaperII.PCMNativeCert
open PaperI.Native

structure Cert where
  time : Word
  degree : Word
  trace : Word
  clock : List Word

def unary (w : Word) : Bool := w.all id
def tau (c : Cert) : Nat := c.time.length
def deg (c : Cert) : Nat := c.degree.length

def checkedRows (k : Kind) (E F : Word) (c : Cert) : Option (Code × List Config) := do
  let C ← parseMarked k E
  let raw ← unmark F
  let (rank,wire) ← unpackTrace k C.q raw.length (tau c) c.trace
  if checkWireTrace k E F (tau c) rank wire then
    let rows ← decodeList (decodeWire k C.q raw.length (tau c)) wire
    some (C,rows)
  else none

theorem checkedRows_sound {k E F c C Z}
    (hc : checkedRows k E F c = some (C,Z)) :
    parseMarked k E = some C ∧ ∃ raw, unmark F = some raw ∧
      RowsSem k (some C) raw (tau c) Z := by
  unfold checkedRows at hc
  cases he : parseMarked k E with
  | none => simp [he] at hc
  | some C' =>
    cases hf : unmark F with
    | none => simp [he,hf] at hc
    | some raw =>
      cases hw : unpackTrace k C'.q raw.length (tau c) c.trace with
      | none => simp [he,hf,hw] at hc
      | some p =>
        obtain ⟨rank,wire⟩ := p
        by_cases hwire : checkWireTrace k E F (tau c) rank wire = true
        · cases hz : decodeList (decodeWire k C'.q raw.length (tau c)) wire with
          | none => simp [he,hf,hw,hwire,hz,Bind.bind,Option.bind] at hc
          | some Z' =>
            simp [he,hf,hw,hwire,hz,Bind.bind,Option.bind] at hc
            obtain ⟨rfl,rfl⟩ := hc
            refine ⟨rfl,raw,rfl,?_⟩
            have hM : traceMachine k E = some C' := by simp [traceMachine,he]
            obtain ⟨_,Y,hy,hsem⟩ := (wireTrace_exact hf).mp hwire
            rw [hM] at hy hsem
            simp only [codeQ] at hy
            rw [hz] at hy
            cases hy
            exact hsem
        · simp [he,hf,hw,hwire,Bind.bind,Option.bind] at hc

/-- The exact clock in the manuscript uses marker-stripped input length
plus two. Physical marked length F.length equals raw length+1, so the
actual base must be F.length+1. -/
def terminal (k : Kind) (E F : Word) (c : Cert) : Option (Code × Config) := do
  let (C,Z) ← checkedRows k E F c
  let t := tau c
  let d := deg c
  let last := Z.getD t (initial k (some C) t)
  if unary c.time && unary c.degree &&
      (ClockRecord.check (F.length+1) t d c.clock) &&
      ((List.range t).all fun i => (Z.getD i (initial k (some C) t)).state < C.q) &&
      (last.state == C.q || last.state == C.q+1) then
    some (C,last)
  else none

theorem terminal_sound {k E F c C last}
    (hc : terminal k E F c = some (C,last)) :
    parseMarked k E = some C ∧ ∃ raw Z,
      unmark F = some raw ∧
      firstTerminalRows k C raw (tau c) Z ∧
      0 < deg c ∧ tau c ≤ (raw.length+2)^(deg c) ∧
      last = Z.getD (tau c) (initial k (some C) (tau c)) := by
  unfold terminal at hc
  cases hrows : checkedRows k E F c with
  | none => simp [hrows] at hc
  | some p =>
    obtain ⟨C',Z⟩ := p
    simp [hrows,Bind.bind,Option.bind] at hc
    obtain ⟨⟨⟨⟨⟨_,_⟩,hclock⟩,hlive⟩,hterm⟩,rfl,rfl⟩ := hc
    obtain ⟨he,raw,hf,hs⟩ := checkedRows_sound hrows
    have hh := (ClockRecord.clock_check_iff _ _ _ _).mp hclock
    have hlen : F.length+1 = raw.length+2 := by
      rw [unmark_exact hf]
      simp [mark]
    refine ⟨he,raw,Z,hf,⟨hs,by omega,hlive,hterm⟩,by omega,?_,rfl⟩
    simpa [hlen] using hh.2.2.2.2

def decision (E F : Word) (c : Cert) : Option Bool := do
  let (C,z) ← terminal .decision E F c
  some (z.state == C.q)

def search (E F : Word) (c : Cert) : Option Word := do
  let (C,z) ← terminal .search E F c
  if z.state == C.q then some z.output else none

theorem make_terminal_cert {k : Kind} {E raw : Word} {C : Code} {Z : List Config}
    {t d : Nat} (hk : parseMarked k E = some C)
    (ht : firstTerminalRows k C raw t Z) (hd : 0 < d)
    (hclock : t ≤ (raw.length+2)^d) :
    ∃ c : Cert, tau c = t ∧ deg c = d ∧
      terminal k E (mark raw) c = some (C,Z.getD t (initial k (some C) t)) := by
  have hcheck : checkRows k (some C) raw t Z = true := (checkRows_exact _ _ _ _ _).mpr ht.1
  let w := packTrace k C.q raw.length t (rankRows C.q) (Z.map (encodeWire k C.q raw.length t))
  have hw : checkPackedTrace k E (mark raw) t w = true := checked_packed_roundtrip_valid hk hcheck
  let c : Cert := ⟨List.replicate t true,List.replicate d true,w,
    ClockRecord.rectangle (raw.length+2) t d⟩
  have hτ : tau c = t := by simp [tau,c]
  have hdeg : deg c = d := by simp [deg,c]
  have hm := traceMachine_valid hk
  have hcheck' := hw
  unfold checkPackedTrace at hcheck'
  rw [unmark_mark,hm] at hcheck'
  simp only [codeQ] at hcheck'
  cases hu : unpackTrace k C.q raw.length t w with
  | none => simp [hu] at hcheck'
  | some p =>
    obtain ⟨R,Z'⟩ := p
    simp only [hu] at hcheck'
    have hwire : checkWireTrace k E (mark raw) t R Z' = true := hcheck'
    obtain ⟨_,cs,hdecode,hsem⟩ := (wireTrace_exact (unmark_mark raw)).mp hwire
    rw [hm] at hdecode hsem
    simp only [codeQ] at hdecode
    have heq : cs = Z := chain_unique _ hsem.2.2 ht.1.2.2
      (hsem.2.1.trans ht.1.2.1.symm) (hsem.1.trans ht.1.1.symm)
    subst cs
    have hr : checkedRows k E (mark raw) c = some (C,Z) := by
      simp [checkedRows,hk,unmark_mark,c,hu,hwire,hdecode,Bind.bind,Option.bind,tau]
    have hclockcheck : ClockRecord.check (raw.length+2) t d
        (ClockRecord.rectangle (raw.length+2) t d) = true :=
      (ClockRecord.clock_check_iff _ _ _ _).mpr ⟨by omega,by have := ht.2.1; omega,by omega,rfl,hclock⟩
    refine ⟨c,hτ,hdeg,?_⟩
    rw [terminal,hr]
    simp [hτ,hdeg,Bind.bind,Option.bind,unary,c,mark,hclockcheck]
    exact ⟨ht.2.2.1,fun hn => ht.2.2.2.resolve_left hn⟩

theorem decision_sound {E F c b}
    (h : decision E F c = some b) :
    ∃ C raw Z, parseMarked .decision E = some C ∧ unmark F = some raw ∧
      firstTerminalRows .decision C raw (tau c) Z ∧ 0 < deg c ∧
      tau c ≤ (raw.length+2)^deg c ∧
      (Z.getD (tau c) (initial .decision (some C) (tau c))).state =
        (if b then C.q else C.q+1) := by
  unfold decision at h
  cases ht : terminal .decision E F c with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨C,z⟩ := p
    simp [ht,Bind.bind,Option.bind] at h
    obtain ⟨he,raw,Z,hf,hrows,hd,hh,hl⟩ := terminal_sound ht
    refine ⟨C,raw,Z,he,hf,hrows,hd,hh,?_⟩
    rw [←hl,←h]
    have ht' := hrows.2.2.2
    rw [←hl] at ht'
    rcases ht' with hs|hs <;> simp [hs]

theorem search_sound {E F c w}
    (h : search E F c = some w) :
    ∃ C raw Z, parseMarked .search E = some C ∧ unmark F = some raw ∧
      firstTerminalRows .search C raw (tau c) Z ∧ 0 < deg c ∧
      tau c ≤ (raw.length+2)^deg c ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).state = C.q ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).output = w := by
  unfold search at h
  cases ht : terminal .search E F c with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨C,z⟩ := p
    simp [ht,Bind.bind,Option.bind] at h
    obtain ⟨he,raw,Z,hf,hrows,hd,hh,hl⟩ := terminal_sound ht
    exact ⟨C,raw,Z,he,hf,hrows,hd,hh,by rw [←hl]; exact h.1,by rw [←hl]; exact h.2⟩

#print axioms checkedRows_sound
#print axioms terminal_sound
#print axioms make_terminal_cert
#print axioms decision_sound
#print axioms search_sound
end ATG.PaperII.PCMNativeCert
