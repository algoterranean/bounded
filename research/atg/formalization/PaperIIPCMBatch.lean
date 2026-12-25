import PaperIIPCMNativeCert
import PaperIIPCM

/-! A complete indexed membership history batch, and first-r witness
failure batch. Each record checks literal actual native first-terminal
execution and the declared code degree, including negative membership
verdicts. No variable code is simulated through a potentially huge
claimed clock. The enumeration transcript and elementary learner
prefix supply their respective exact code/permit interfaces separately. -/
namespace ATG.PaperII.PCMBatch
open PaperI.Native PCMNativeCert

def unaryInput (m : Nat) : Word := mark (List.replicate m true)

def suppliedDecision (E F : Word) (d : Nat) (c : Cert) : Option Bool :=
  if deg c = d then decision E F c else none

def suppliedSearch (E F : Word) (d : Nat) (c : Cert) : Option Word :=
  if deg c = d then search E F c else none

theorem suppliedDecision_sound {E F d c b}
    (h : suppliedDecision E F d c = some b) :
    ∃ C raw Z, parseMarked .decision E = some C ∧ unmark F = some raw ∧
      firstTerminalRows .decision C raw (tau c) Z ∧ 0 < d ∧
      tau c ≤ (raw.length+2)^d ∧
      (Z.getD (tau c) (initial .decision (some C) (tau c))).state =
        (if b then C.q else C.q+1) := by
  unfold suppliedDecision at h
  split at h
  · rename_i hd
    simpa [hd] using decision_sound h
  · contradiction

theorem suppliedSearch_sound {E F d c w}
    (h : suppliedSearch E F d c = some w) :
    ∃ C raw Z, parseMarked .search E = some C ∧ unmark F = some raw ∧
      firstTerminalRows .search C raw (tau c) Z ∧ 0 < d ∧
      tau c ≤ (raw.length+2)^d ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).state = C.q ∧
      (Z.getD (tau c) (initial .search (some C) (tau c))).output = w := by
  unfold suppliedSearch at h
  split at h
  · rename_i hd
    simpa [hd] using search_sound h
  · contradiction

/-- Literal exact consecutive membership record index 0,...,m.
The extra s=0 convention is harmless for the unary PCM tail. -/
def batchAux (E : Word) (d : Nat) : Nat → List Cert → Option (List Bool)
  | _, [] => some []
  | i,c::cs => do
    let b ← suppliedDecision E (unaryInput i) d c
    let bs ← batchAux E d (i+1) cs
    some (b::bs)

def memberBatch (E : Word) (d m : Nat) (cs : List Cert) : Option (List Bool) :=
  if cs.length = m+1 then batchAux E d 0 cs else none

theorem batchAux_exact (E : Word) (d i : Nat) (cs : List Cert) (bs : List Bool) :
    batchAux E d i cs = some bs ↔ bs.length = cs.length ∧
      ∀ j c, cs[j]? = some c → ∃ b, bs[j]? = some b ∧
        suppliedDecision E (unaryInput (i+j)) d c = some b := by
  induction cs generalizing i bs with
  | nil => cases bs <;> simp [batchAux]
  | cons c cs ih =>
    cases bs with
    | nil =>
      simp [batchAux,Bind.bind,Option.bind]
      cases h : suppliedDecision E (unaryInput i) d c <;> simp
      cases h : batchAux E d (i+1) cs <;> simp
    | cons b bs =>
      constructor
      · intro h
        cases hb : suppliedDecision E (unaryInput i) d c with
        | none => simp [batchAux,hb,Bind.bind,Option.bind] at h
        | some b' =>
          cases hbs : batchAux E d (i+1) cs with
          | none => simp [batchAux,hb,hbs,Bind.bind,Option.bind] at h
          | some bs' =>
            simp [batchAux,hb,hbs,Bind.bind,Option.bind] at h
            obtain ⟨rfl,rfl⟩ := h
            obtain ⟨hl,hm⟩ := (ih (i+1) bs').mp hbs
            refine ⟨by simp [hl],?_⟩
            intro j c' hc'
            cases j with
            | zero =>
              simp at hc'
              subst c'
              exact ⟨b',rfl,by simpa using hb⟩
            | succ j =>
              obtain ⟨b',hb',hv⟩ := hm j c' hc'
              exact ⟨b',hb',by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv⟩
      · rintro ⟨hl,hm⟩
        obtain ⟨b',hb',hv⟩ := hm 0 c rfl
        simp at hb'
        subst b'
        have htail : batchAux E d (i+1) cs = some bs := (ih _ _).mpr
          ⟨by simpa using hl,fun j c' hc' => by
            obtain ⟨b',hb',hv⟩ := hm (j+1) c' hc'
            exact ⟨b',hb',by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv⟩⟩
        have hv' : suppliedDecision E (unaryInput i) d c = some b := by simpa using hv
        simp [batchAux,hv',htail,Bind.bind,Option.bind]

theorem memberBatch_sound (E : Word) (d m : Nat) (cs : List Cert) (bs : List Bool)
    (h : memberBatch E d m cs = some bs) :
    cs.length=m+1 ∧ bs.length=m+1 ∧
      ∀ j, j ≤ m → ∃ c b, cs[j]?=some c ∧ bs[j]?=some b ∧
        suppliedDecision E (unaryInput j) d c = some b := by
  unfold memberBatch at h
  split at h
  · rename_i he
    obtain ⟨hl,hc⟩ := (batchAux_exact E d 0 cs bs).mp h
    refine ⟨he,hl.trans he,?_⟩
    intro j hj
    have hlt : j < cs.length := by omega
    let c := cs[j]
    have hc' : cs[j]? = some c := by simp [c,hlt]
    obtain ⟨b,hb,hv⟩ := hc j c hc'
    exact ⟨c,b,hc',hb,by simpa using hv⟩
  · contradiction

/-- A literal first-r list of actually accepted search records. The
same genuine raw formula is tested against every returned word. -/
def failuresAux (E : Nat → Word) (degree : Nat → Nat) (m : Nat) (F : Word) :
    Nat → List Cert → Bool
  | _,[] => true
  | j,c::cs =>
    match suppliedSearch (E j) (unaryInput m) (degree j) c with
    | none => false
    | some w => !RawParser.verify F w && failuresAux E degree m F (j+1) cs

def firstFailures (E : Nat → Word) (degree : Nat → Nat) (r m : Nat) (F : Word)
    (cs : List Cert) : Bool :=
  (cs.length == r) && failuresAux E degree m F 0 cs

theorem failuresAux_sound (E : Nat → Word) (degree : Nat → Nat) (m : Nat) (F : Word)
    (i : Nat) (cs : List Cert) (h : failuresAux E degree m F i cs = true) :
    ∀ j c, cs[j]? = some c →
      ∃ w, suppliedSearch (E (i+j)) (unaryInput m) (degree (i+j)) c = some w ∧
        RawParser.verify F w = false := by
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    cases hh : suppliedSearch (E i) (unaryInput m) (degree i) c with
    | none => simp [failuresAux,hh] at h
    | some w =>
      simp [failuresAux,hh] at h
      intro j c' hc'
      cases j with
      | zero =>
        simp at hc'
        subst c'
        exact ⟨w,by simpa using hh,h.1⟩
      | succ j =>
        obtain ⟨w',hw',hf⟩ := ih (i+1) h.2 j c' hc'
        exact ⟨w',by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hw',hf⟩

theorem firstFailures_sound (E : Nat → Word) (degree : Nat → Nat) (r m : Nat) (F : Word)
    (cs : List Cert) (h : firstFailures E degree r m F cs = true) :
    ∀ j, j < r → ∃ c w, cs[j]? = some c ∧
      suppliedSearch (E j) (unaryInput m) (degree j) c = some w ∧
      RawParser.verify F w = false := by
  simp [firstFailures] at h
  intro j hj
  have hlt : j < cs.length := by omega
  let c := cs[j]
  have hc : cs[j]?=some c := by simp [c,hlt]
  obtain ⟨w,hw,hf⟩ := failuresAux_sound E degree m F 0 cs h.2 j c hc
  exact ⟨c,w,hc,by simpa using hw,hf⟩

#print axioms suppliedDecision_sound
#print axioms suppliedSearch_sound
#print axioms batchAux_exact
#print axioms memberBatch_sound
#print axioms failuresAux_sound
#print axioms firstFailures_sound
end ATG.PaperII.PCMBatch
