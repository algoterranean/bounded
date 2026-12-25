import PaperIIPCMNativeCert
import PaperIIPCMEnum

/-! Literal exact-clock data for ALL clocked table descriptors, including
timeouts and malformed code. This supplies an effective enumeration of
total finite membership/acceptance/witness routines without testing
whether an arbitrary machine is globally total. A timeout is certified
at the exact full clock, not confused with an earlier first-terminal
negative verdict. Native terminal states freeze by the existing core. -/
namespace ATG.PaperII.PCMClocked
open PaperI.Native PCMNativeCert PCMEnum

def base (F : Word) : Nat := F.length+1

def exactClock (F : Word) (d : Nat) (c : Cert) : Bool :=
  unary c.time && unary c.degree && (deg c == d) &&
  (0 < d) && (0 < tau c) &&
  (c.clock == ClockRecord.rectangle (base F) (tau c+1) d) &&
  (cappedValue (base F) (tau c+1) d == tau c)

theorem exactClock_sound {F d c} (h : exactClock F d c = true) :
    deg c = d ∧ 0 < d ∧ tau c = (base F)^d := by
  simp only [exactClock,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,hd⟩,hd'⟩,ht⟩,_⟩,hv⟩ := h
  rw [cappedValue_eq (base F) (tau c+1) d (by simp [base]) (by omega)] at hv
  exact ⟨hd,hd',by omega⟩

theorem exactClock_complete (F : Word) (d : Nat) (hd : 0 < d) (trace : Word) :
    let t := (base F)^d
    exactClock F d ⟨List.replicate t true,List.replicate d true,trace,
      ClockRecord.rectangle (base F) (t+1) d⟩ = true := by
  let t := (base F)^d
  have ht : 0 < t := Nat.pow_pos (by simp [base])
  have hv : cappedValue (base F) (t+1) d = t := by
    rw [cappedValue_eq (base F) (t+1) d (by simp [base]) (by omega)]
    change min (t+1) t = t
    omega
  simp [exactClock,tau,deg,unary,hd,ht,hv,t]

def fullLast (k : Kind) (E F : Word) (d : Nat) (c : Cert) : Option (Code × Config) := do
  if exactClock F d c then
    let (C,Z) ← checkedRows k E F c
    some (C,Z.getD (tau c) (initial k (some C) (tau c)))
  else none

/-- Ordinary actual semantic evaluator. Work can be huge at a variable
degree, but *this* runs only in the outside fair learner or on a fixed
descriptor. The certificate verifier below never computes this power. -/
def actualLast (k : Kind) (E F : Word) (d : Nat) : Option (Code × Config) := do
  let C ← parseMarked k E
  let raw ← unmark F
  let t := (raw.length+2)^d
  let Z := makeChain (step k (some C) raw) (initial k (some C) t) t
  some (C,Z.getD t (initial k (some C) t))

theorem fullLast_sound {k E F d c C z}
    (h : fullLast k E F d c = some (C,z)) :
    actualLast k E F d = some (C,z) := by
  unfold fullLast at h
  by_cases hc : exactClock F d c = true
  · simp [hc,Bind.bind,Option.bind] at h
    cases hr : checkedRows k E F c with
    | none => simp [hr] at h
    | some p =>
      obtain ⟨C',Z⟩ := p
      simp [hr] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨hE,raw,hF,hsem⟩ := checkedRows_sound hr
      obtain ⟨_,_,ht⟩ := exactClock_sound hc
      have hbase : base F = raw.length+2 := by
        rw [unmark_exact hF]
        simp [base,mark]
      have ht' : tau c = (raw.length+2)^d := by simpa [hbase] using ht
      let Y := makeChain (step k (some C') raw) (initial k (some C') (tau c)) (tau c)
      have hy : checkRows k (some C') raw (tau c) Y = true :=
        (checkRows_exact _ _ _ _ _).mpr
          ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
      have hz : checkRows k (some C') raw (tau c) Z = true :=
        (checkRows_exact _ _ _ _ _).mpr hsem
      have he := checkRows_unique hz hy
      simp [actualLast,hE,hF,Bind.bind,Option.bind,he,Y,ht']
  · simp [hc] at h

theorem fullLast_complete {k E F d C z}
    (hd : 0 < d) (h : actualLast k E F d = some (C,z)) :
    ∃ c, fullLast k E F d c = some (C,z) := by
  unfold actualLast at h
  cases he : parseMarked k E with
  | none => simp [he] at h
  | some C' =>
    cases hf : unmark F with
    | none => simp [he,hf] at h
    | some raw =>
      simp [he,hf,Bind.bind,Option.bind] at h
      obtain ⟨rfl,rfl⟩ := h
      let t := (raw.length+2)^d
      let Z := makeChain (step k (some C') raw) (initial k (some C') t) t
      have hz : checkRows k (some C') raw t Z = true :=
        (checkRows_exact _ _ _ _ _).mpr
          ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
      let w := packTrace k C'.q raw.length t (rankRows C'.q) (Z.map (encodeWire k C'.q raw.length t))
      have hw := checked_packed_roundtrip_valid he hz
      have hm := traceMachine_valid he
      have hF := unmark_exact hf
      have hbase : base F = raw.length+2 := by rw [hF]; simp [base,mark]
      let c : Cert := ⟨List.replicate t true,List.replicate d true,w,
        ClockRecord.rectangle (base F) (t+1) d⟩
      have ht : tau c = t := by simp [tau,c]
      have hc : exactClock F d c = true := by
        have h := exactClock_complete F d hd w
        simpa [c,t,hbase] using h
      have hwirecheck := hw
      change checkPackedTrace k E (mark raw) t w = true at hwirecheck
      unfold checkPackedTrace at hwirecheck
      rw [unmark_mark,hm] at hwirecheck
      simp only [codeQ] at hwirecheck
      cases hu : unpackTrace k C'.q raw.length t w with
      | none => simp [hu] at hwirecheck
      | some p =>
        obtain ⟨R,ws⟩ := p
        simp only [hu] at hwirecheck
        have hw' : checkWireTrace k E (mark raw) t R ws = true := hwirecheck
        obtain ⟨_,cs,hdec,hsem⟩ := (wireTrace_exact (unmark_mark raw)).mp hw'
        rw [hm] at hdec hsem
        simp only [codeQ] at hdec
        have hcs := (checkRows_exact _ _ _ _ _).mpr hsem
        have heq := checkRows_unique hcs hz
        subst cs
        have hr : checkedRows k E F c = some (C',Z) := by
          rw [hF]
          simp [checkedRows,he,unmark_mark,c,tau,hu,hw',hdec,Bind.bind,Option.bind]
        exact ⟨c,by simp [fullLast,hc,hr,ht,Z,t,Bind.bind,Option.bind]⟩

/-- Clocked total Boolean and word semantics, on every raw input,
including malformed code, malformed physical input, timeout and NO. -/
def decisionValue (r : Routine) (F : Word) : Bool :=
  match actualLast .decision r.code F r.degree with
  | none => false
  | some (C,z) => z.state == C.q

def searchValue (r : Routine) (F : Word) : Word :=
  match actualLast .search r.code F r.degree with
  | none => []
  | some (C,z) => if z.state == C.q then z.output else []

def decisionCert (r : Routine) (F : Word) (c : Cert) : Option Bool :=
  if (parseMarked .decision r.code).isNone || (unmark F).isNone then some false
  else do
    let (C,z) ← fullLast .decision r.code F r.degree c
    some (z.state == C.q)

def searchCert (r : Routine) (F : Word) (c : Cert) : Option Word :=
  if (parseMarked .search r.code).isNone || (unmark F).isNone then some []
  else do
    let (C,z) ← fullLast .search r.code F r.degree c
    some (if z.state == C.q then z.output else [])

theorem decisionCert_sound {r F c v} (h : decisionCert r F c = some v) :
    decisionValue r F = v := by
  unfold decisionCert at h
  split at h
  · rename_i hi
    simp at h
    subst v
    simp only [Bool.or_eq_true,Option.isNone_iff_eq_none] at hi
    rcases hi with he|hf
    · simp [decisionValue,actualLast,he]
    · cases he : parseMarked .decision r.code <;> simp [decisionValue,actualLast,he,hf]
  · cases hh : fullLast .decision r.code F r.degree c with
    | none => simp [hh] at h
    | some p =>
      obtain ⟨C,z⟩ := p
      simp [hh,Bind.bind,Option.bind] at h
      rw [←h,decisionValue,fullLast_sound hh]

theorem searchCert_sound {r F c w} (h : searchCert r F c = some w) :
    searchValue r F = w := by
  unfold searchCert at h
  split at h
  · rename_i hi
    simp at h
    subst w
    simp only [Bool.or_eq_true,Option.isNone_iff_eq_none] at hi
    rcases hi with he|hf
    · simp [searchValue,actualLast,he]
    · cases he : parseMarked .search r.code <;> simp [searchValue,actualLast,he,hf]
  · cases hh : fullLast .search r.code F r.degree c with
    | none => simp [hh] at h
    | some p =>
      obtain ⟨C,z⟩ := p
      simp [hh,Bind.bind,Option.bind] at h
      rw [←h,searchValue,fullLast_sound hh]
      simp

def dummy : Cert := ⟨[],[],[],[]⟩

theorem decisionCert_complete (r : Routine) (F : Word) :
    ∃ c, decisionCert r F c = some (decisionValue r F) := by
  cases he : parseMarked .decision r.code with
  | none => exact ⟨dummy,by simp [decisionCert,decisionValue,actualLast,he]⟩
  | some C =>
    cases hf : unmark F with
    | none => exact ⟨dummy,by simp [decisionCert,decisionValue,actualLast,he,hf]⟩
    | some raw =>
      cases hh : actualLast .decision r.code F r.degree with
      | none => simp [actualLast,he,hf] at hh
      | some p =>
        obtain ⟨C,z⟩ := p
        obtain ⟨c,hc⟩ := fullLast_complete (by simp [Routine.degree]) hh
        exact ⟨c,by simp [decisionCert,he,hf,hc,decisionValue,hh,Bind.bind,Option.bind]⟩

theorem searchCert_complete (r : Routine) (F : Word) :
    ∃ c, searchCert r F c = some (searchValue r F) := by
  cases he : parseMarked .search r.code with
  | none => exact ⟨dummy,by simp [searchCert,searchValue,actualLast,he]⟩
  | some C =>
    cases hf : unmark F with
    | none => exact ⟨dummy,by simp [searchCert,searchValue,actualLast,he,hf]⟩
    | some raw =>
      cases hh : actualLast .search r.code F r.degree with
      | none => simp [actualLast,he,hf] at hh
      | some p =>
        obtain ⟨C,z⟩ := p
        obtain ⟨c,hc⟩ := fullLast_complete (by simp [Routine.degree]) hh
        exact ⟨c,by simp [searchCert,he,hf,hc,searchValue,hh,Bind.bind,Option.bind]⟩

#print axioms exactClock_sound
#print axioms exactClock_complete
#print axioms fullLast_sound
#print axioms fullLast_complete
#print axioms decisionCert_sound
#print axioms searchCert_sound
#print axioms decisionCert_complete
#print axioms searchCert_complete
end ATG.PaperII.PCMClocked
