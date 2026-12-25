import PaperIIPCMNumericTrace
import PaperIIPCMEvents

/-! A literal certificate-dovetailer with polynomial-bounded round
structure. At ordinal s inspect exactly wordAt s, never run a variable
clock or a partial computation to convergence. A conflict certificate
contains all three actual complete traces; a numeric certificate also
contains one genuine conflict record at that row, so no numeric
obligation is created without a conflict. No assumption on any
common discovery speed. We use one checked candidate per round;
the PCM proof requires only a monotone sound and complete log,
not a precise machine elapsed-step indexing. R can recompute m
rounds in fixed polynomial time provided the explicit finite trace
checkers have their ordinary polynomial implementations. -/
namespace ATG.PaperII.PCMLiteralLearner
open PCMEnum PCMClocked PCMClockedChecker PCMNumericTrace
open PCMNativeCert PCMFiniteLog
open ConePack
open PCMCheckerWord (encodeCert decodeCert)

structure ConflictData where
  r : Word
  j : Word
  m : Word
  F : Word
  base : Word
  sCert : Cert
  qCert : Cert
  hCert : Cert

def verifyConflict (c : ConflictData) : Bool :=
  let r := c.r.length
  let j := c.j.length
  let m := c.m.length
  (decisionCert (specAt r).1 (PCMBatch.unaryInput m) c.sCert == some true) &&
  (decisionCert (specAt r).2.1 (PCMChecker.queryInput m c.F c.base) c.qCert == some true) &&
  match searchCert (routineAt j) (PCMBatch.unaryInput m) c.hCert with
  | none => false
  | some w => V c.F w

theorem verifyConflict_sound {c : ConflictData}
    (h : verifyConflict c = true) : C c.r.length c.j.length c.m.length := by
  simp only [verifyConflict,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hs,hq⟩,hh⟩ := h
  cases hw : searchCert (routineAt c.j.length) (PCMBatch.unaryInput c.m.length) c.hCert with
  | none => simp [hw] at hh
  | some w =>
    simp [hw] at hh
    have he : H c.j.length c.m.length = w := searchCert_sound hw
    exact ⟨decisionCert_sound hs,c.F,c.base,decisionCert_sound hq,by simpa [he] using hh⟩

theorem verifyConflict_complete {r j m : Nat} (h : C r j m) :
    ∃ c : ConflictData, c.r.length=r ∧ c.j.length=j ∧ c.m.length=m ∧ verifyConflict c = true := by
  obtain ⟨hs,F,base,hq,hv⟩ := h
  obtain ⟨s,hs'⟩ := decisionCert_complete (specAt r).1 (PCMBatch.unaryInput m)
  obtain ⟨q,hq'⟩ := decisionCert_complete (specAt r).2.1 (PCMChecker.queryInput m F base)
  obtain ⟨h,hh⟩ := searchCert_complete (routineAt j) (PCMBatch.unaryInput m)
  change decisionCert (specAt r).1 (PCMBatch.unaryInput m) s = some (S r m) at hs'
  change decisionCert (specAt r).2.1 (PCMChecker.queryInput m F base) q = some (Q r m F base) at hq'
  change searchCert (routineAt j) (PCMBatch.unaryInput m) h = some (H j m) at hh
  let c : ConflictData := ⟨List.replicate r true,List.replicate j true,List.replicate m true,F,base,s,q,h⟩
  exact ⟨c,by simp [c],by simp [c],by simp [c],by simp [verifyConflict,c,hs',hq',hh,hs,hq,hv]⟩

def encodeConflict (c : ConflictData) : Word :=
  encode [c.r,c.j,c.m,c.F,c.base,encodeCert c.sCert,encodeCert c.qCert,encodeCert c.hCert]

def decodeConflict (w : Word) : Option ConflictData := do
  match ← decode w with
  | [r,j,m,F,base,s,q,h] => do
    let s ← decodeCert s
    let q ← decodeCert q
    let h ← decodeCert h
    some ⟨r,j,m,F,base,s,q,h⟩
  | _ => none

theorem decodeConflict_complete (c : ConflictData) :
    decodeConflict (encodeConflict c) = some c := by
  cases c
  simp [encodeConflict,decodeConflict,decode_complete,PCMCheckerWord.decodeCert_complete,Bind.bind,Option.bind]

/-- A numeric event carries its actual conflict certificate as well.
The output bound B is a binary Nat, not a unary string of length B. -/
def eventAt (w : Word) : List Event :=
  match decode w with
  | some [p] =>
    match decodeConflict p with
    | some c => if verifyConflict c then [.conflict c.r.length c.j.length c.m.length] else []
    | none => []
  | some [p,n] =>
    match decodeConflict p,decodeCert n with
    | some c,some t =>
      if verifyConflict c then
        match numericCert c.r.length c.j.length t with
        | some B => [.conflict c.r.length c.j.length c.m.length,.numeric c.r.length c.j.length B]
        | none => [.conflict c.r.length c.j.length c.m.length]
      else []
    | _,_ => []
  | _ => []

theorem eventAt_conflict_sound {w r j m}
    (h : Event.conflict r j m ∈ eventAt w) : C r j m := by
  unfold eventAt at h
  cases hd : decode w with
  | none => simp [hd] at h
  | some ws =>
    cases ws with
    | nil => simp [hd] at h
    | cons p ws =>
      cases ws with
      | nil =>
        cases hc : decodeConflict p with
        | none => simp [hd,hc] at h
        | some c =>
          by_cases hv : verifyConflict c = true
          · simp [hd,hc,hv] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            exact verifyConflict_sound hv
          · simp [hd,hc,hv] at h
      | cons n ws =>
        cases ws with
        | nil =>
          cases hc : decodeConflict p <;> cases ht : decodeCert n <;> simp [hd,hc,ht] at h
          rename_i c t
          by_cases hv : verifyConflict c = true
          · cases hn : numericCert c.r.length c.j.length t <;> simp [hv,hn] at h
            all_goals obtain ⟨rfl,rfl,rfl⟩ := h; exact verifyConflict_sound hv
          · simp [hv] at h
        | cons a ws => simp [hd] at h

theorem eventAt_numeric_sound {w r j B}
    (h : Event.numeric r j B ∈ eventAt w) : bound r j = some B := by
  unfold eventAt at h
  cases hd : decode w with
  | none => simp [hd] at h
  | some ws =>
    cases ws with
    | nil => simp [hd] at h
    | cons p ws =>
      cases ws with
      | nil =>
        cases hc : decodeConflict p with
        | none => simp [hd,hc] at h
        | some c =>
          by_cases hv : verifyConflict c = true <;> simp [hd,hc,hv] at h
      | cons n ws =>
        cases ws with
        | nil =>
          cases hc : decodeConflict p <;> cases ht : decodeCert n <;> simp [hd,hc,ht] at h
          rename_i c t
          by_cases hv : verifyConflict c = true
          · cases hn : numericCert c.r.length c.j.length t <;> simp [hv,hn] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            exact bound_sound hn
          · simp [hv] at h
        | cons a ws => simp [hd] at h

theorem eventAt_conflict_complete {r j m} (h : C r j m) :
    ∃ w, Event.conflict r j m ∈ eventAt w := by
  obtain ⟨c,hr,hj,hm,hv⟩ := verifyConflict_complete h
  exact ⟨encode [encodeConflict c],by simp [eventAt,decode_complete,decodeConflict_complete,hv,hr,hj,hm]⟩

theorem eventAt_numeric_complete {r j B}
    (hconf : ∃ m, C r j m) (hb : bound r j = some B) :
    ∃ w, Event.numeric r j B ∈ eventAt w := by
  obtain ⟨m,hm⟩ := hconf
  obtain ⟨c,hr,hj,hm',hv⟩ := verifyConflict_complete hm
  obtain ⟨t,ht⟩ := bound_complete hb
  exact ⟨encode [encodeConflict c,encodeCert t],by
    simp [eventAt,decode_complete,decodeConflict_complete,PCMCheckerWord.decodeCert_complete,hv,ht,hr,hj]⟩

def round (s : Nat) : List Event := Event.enumerated s :: eventAt (wordAt s)
def logAt (s : Nat) : List Event := (List.range (s+1)).flatMap round

def actualLog : Log C bound where
  logAt := logAt
  prefix_mono := by
    intro s t h e he
    obtain ⟨u,hu,he'⟩ := List.mem_flatMap.mp he
    exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr (by have := List.mem_range.mp hu; omega),he'⟩
  conflict_sound := by
    intro s r j m h
    obtain ⟨_,_,he⟩ := List.mem_flatMap.mp h
    simp [round] at he
    exact eventAt_conflict_sound he
  conflict_complete := by
    intro r j m h
    obtain ⟨w,hw⟩ := eventAt_conflict_complete h
    refine ⟨wordCode w,List.mem_flatMap.mpr ⟨wordCode w,by simp,?_⟩⟩
    simp [round,wordAt_complete,hw]
  numeric_sound := by
    intro s r j B h
    obtain ⟨_,_,he⟩ := List.mem_flatMap.mp h
    simp [round] at he
    exact eventAt_numeric_sound he
  numeric_complete := by
    intro r j B hconf hb
    obtain ⟨w,hw⟩ := eventAt_numeric_complete hconf hb
    refine ⟨wordCode w,List.mem_flatMap.mpr ⟨wordCode w,by simp,?_⟩⟩
    simp [round,wordAt_complete,hw]
  enum_complete := by
    intro r
    exact ⟨r,List.mem_flatMap.mpr ⟨r,by simp,by simp [round]⟩⟩

noncomputable def actualEvents : PCMFinite.Events C bound := toEvents actualLog

noncomputable def actualR : Nat → Word → Word → Bool := PCMClockedChecker.R actualEvents

theorem actualR_sound (m : Nat) (F w : Word) (h : actualR m F w = true) :
    ∃ r c, PCMFinite.permit actualEvents S r m = true ∧ Q r m F c = true ∧
      ∀ j, j < r → V F (H j m) = false :=
  R_sound actualEvents m F w h

theorem actualR_complete (r m : Nat) (F c : Word)
    (hperm : PCMFinite.permit actualEvents S r m = true)
    (hq : Q r m F c = true) (hf : ∀ j, j < r → V F (H j m) = false) :
    ∃ w, actualR m F w = true :=
  R_complete actualEvents r m F c hperm hq hf

#print axioms verifyConflict_sound
#print axioms verifyConflict_complete
#print axioms decodeConflict_complete
#print axioms eventAt_conflict_sound
#print axioms eventAt_numeric_sound
#print axioms eventAt_conflict_complete
#print axioms eventAt_numeric_complete
#print axioms actualLog
#print axioms actualEvents
#print axioms actualR_sound
#print axioms actualR_complete
end ATG.PaperII.PCMLiteralLearner
