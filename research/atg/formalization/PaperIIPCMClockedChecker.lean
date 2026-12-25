import PaperIIPCMClocked
import PaperIIPCMCheckerWord

/-! Concrete clocked descriptor semantics and literal PCM R.
The descriptor decoder is direct and exhaustive, so R need not simulate
a slow enumeration to interpret r. Every clocked code, including bad
tables/timeouts, defines a total candidate under explicit defaults.
Only the elementary learner's finite event prefix remains abstract.
-/
namespace ATG.PaperII.PCMClockedChecker
open PaperI.Native PCMNativeCert PCMEnum PCMClocked PCMFinite
open PCMBatch (unaryInput)
open PCMChecker (Payload queryInput)
open PCMCheckerWord (encodePayload decodePayload)

def S (r m : Nat) : Bool := decisionValue (specAt r).1 (unaryInput m)
def Q (r m : Nat) (F c : Word) : Bool :=
  decisionValue (specAt r).2.1 (queryInput m F c)
def H (j m : Nat) : Word := searchValue (routineAt j) (unaryInput m)
abbrev V := RawParser.verify

def C (r j m : Nat) : Prop :=
  S r m = true ∧ ∃ F c, Q r m F c = true ∧ V F (H j m) = true

def memberAux (r : Nat) : Nat → List Cert → Option (List Bool)
  | _,[] => some []
  | j,c::cs => do
    let v ← decisionCert (specAt r).1 (unaryInput j) c
    let rest ← memberAux r (j+1) cs
    some (v::rest)

def memberBatch (r m : Nat) (cs : List Cert) : Option (List Bool) :=
  if cs.length = m+1 then memberAux r 0 cs else none

theorem memberAux_sound (r i : Nat) (cs : List Cert) (bs : List Bool)
    (h : memberAux r i cs = some bs) :
    bs.length = cs.length ∧ ∀ j, j < cs.length → bs[j]? = some (S r (i+j)) := by
  induction cs generalizing i bs with
  | nil =>
    simp [memberAux] at h
    subst bs
    simp
  | cons c cs ih =>
    cases hv : decisionCert (specAt r).1 (unaryInput i) c with
    | none => simp [memberAux,hv,Bind.bind,Option.bind] at h
    | some v =>
      cases ht : memberAux r (i+1) cs with
      | none => simp [memberAux,hv,ht,Bind.bind,Option.bind] at h
      | some tail =>
        simp [memberAux,hv,ht,Bind.bind,Option.bind] at h
        subst bs
        have hv' : S r i = v := decisionCert_sound hv
        obtain ⟨hl,hm⟩ := ih _ _ ht
        refine ⟨by simp [hl],?_⟩
        intro j hj
        cases j with
        | zero => simp [hv']
        | succ j => simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hm j (by simpa using hj)

theorem memberAux_complete (r i n : Nat) :
    ∃ cs, cs.length = n ∧
      memberAux r i cs = some ((List.range n).map (fun j => S r (i+j))) := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := decisionCert_complete (specAt r).1 (unaryInput i)
    obtain ⟨cs,hlen,hcs⟩ := ih (i+1)
    refine ⟨c::cs,by simp [hlen],?_⟩
    have hc' : decisionCert (specAt r).1 (unaryInput i) c = some (S r i) := hc
    rw [memberAux]
    simp [hc',hcs,List.range_succ_eq_map,Bind.bind,Option.bind,Nat.add_left_comm,Nat.add_comm]

theorem memberBatch_sound (r m : Nat) (cs : List Cert) (bs : List Bool)
    (h : memberBatch r m cs = some bs) :
    ∀ j, j ≤ m → bs[j]?.getD false = S r j := by
  unfold memberBatch at h
  split at h
  · rename_i he
    obtain ⟨_,hh⟩ := memberAux_sound r 0 cs bs h
    intro j hj
    simp [hh j (by omega)]
  · contradiction

theorem memberBatch_complete (r m : Nat) :
    ∃ cs bs, memberBatch r m cs = some bs := by
  obtain ⟨cs,he,hc⟩ := memberAux_complete r 0 (m+1)
  exact ⟨cs,(List.range (m+1)).map (S r),by simp [memberBatch,he,hc]⟩

def failAux (m : Nat) (F : Word) : Nat → List Cert → Bool
  | _,[] => true
  | j,c::cs =>
    match searchCert (routineAt j) (unaryInput m) c with
    | none => false
    | some w => !V F w && failAux m F (j+1) cs

def firstFail (r m : Nat) (F : Word) (cs : List Cert) : Bool :=
  (cs.length == r) && failAux m F 0 cs

theorem failAux_sound (m : Nat) (F : Word) (i : Nat) (cs : List Cert)
    (h : failAux m F i cs = true) :
    ∀ j, j < cs.length → V F (H (i+j) m) = false := by
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    cases he : searchCert (routineAt i) (unaryInput m) c with
    | none => simp [failAux,he] at h
    | some w =>
      simp [failAux,he] at h
      have hw : H i m = w := searchCert_sound he
      intro j hj
      cases j with
      | zero => simpa [hw] using h.1
      | succ j =>
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1) h.2 j (by simpa using hj)

theorem failAux_complete (m : Nat) (F : Word) (i n : Nat)
    (h : ∀ j, j < n → V F (H (i+j) m) = false) :
    ∃ cs, cs.length=n ∧ failAux m F i cs = true := by
  induction n generalizing i with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := searchCert_complete (routineAt i) (unaryInput m)
    have hc' : searchCert (routineAt i) (unaryInput m) c = some (H i m) := hc
    obtain ⟨cs,hl,ht⟩ := ih (i+1) (fun j hj => by
      have h' := h (j+1) (by omega)
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h')
    have hfalse : V F (H i m) = false := by simpa using h 0 (by omega)
    exact ⟨c::cs,by simp [hl],by simp [failAux,hc',hfalse,ht]⟩

theorem firstFail_sound {r m : Nat} {F : Word} {cs : List Cert}
    (h : firstFail r m F cs = true) :
    ∀ j, j < r → V F (H j m) = false := by
  simp [firstFail] at h
  intro j hj
  simpa using failAux_sound m F 0 cs h.2 j (by omega)

theorem firstFail_complete (r m : Nat) (F : Word)
    (h : ∀ j, j < r → V F (H j m) = false) :
    ∃ cs, firstFail r m F cs = true := by
  obtain ⟨cs,hl,hc⟩ := failAux_complete m F 0 r (by simpa using h)
  exact ⟨cs,by simp [firstFail,hl,hc]⟩

variable {b : Nat → Nat → Option Nat} (L : Events C b)

def checker (m : Nat) (F : Word) (p : Payload) : Bool :=
  let r := p.ordinal.length
  if unary p.ordinal then
    match memberBatch r m p.members with
    | none => false
    | some bs =>
      permit L (fun _ j => bs[j]?.getD false) r m &&
      (decisionCert (specAt r).2.1 (queryInput m F p.baseCert) p.acceptance == some true) &&
      firstFail r m F p.failures
  else false

def R (m : Nat) (F w : Word) : Bool :=
  match decodePayload w with
  | none => false
  | some p => checker L m F p

theorem checker_sound (m : Nat) (F : Word) (p : Payload)
    (hp : checker L m F p = true) :
    ∃ r c, permit L S r m = true ∧ Q r m F c = true ∧
      ∀ j, j < r → V F (H j m) = false := by
  unfold checker at hp
  by_cases hu : unary p.ordinal = true
  · simp [hu] at hp
    cases hm : memberBatch p.ordinal.length m p.members with
    | none => simp [hm] at hp
    | some bs =>
      simp [hm] at hp
      obtain ⟨⟨hperm,haccept⟩,hfail⟩ := hp
      have he := memberBatch_sound _ _ _ _ hm
      refine ⟨p.ordinal.length,p.baseCert,?_,decisionCert_sound haccept,firstFail_sound hfail⟩
      rw [PCMChecker.permit_local_eq L S (fun _ j => bs[j]?.getD false) _ _ (fun j hj => (he j hj).symm)]
      exact hperm
  · simp [hu] at hp

theorem R_sound (m : Nat) (F w : Word) (h : R L m F w = true) :
    ∃ r c, permit L S r m = true ∧ Q r m F c = true ∧
      ∀ j, j < r → V F (H j m) = false := by
  unfold R at h
  split at h
  · contradiction
  · exact checker_sound L _ _ _ h

theorem R_complete (r m : Nat) (F c : Word)
    (hperm : permit L S r m = true)
    (hq : Q r m F c = true)
    (hf : ∀ j, j < r → V F (H j m) = false) :
    ∃ w, R L m F w = true := by
  obtain ⟨members,bs,hm⟩ := memberBatch_complete r m
  obtain ⟨acceptance,ha⟩ := decisionCert_complete (specAt r).2.1 (queryInput m F c)
  have ha' : decisionCert (specAt r).2.1 (queryInput m F c) acceptance = some true := by
    change decisionCert (specAt r).2.1 (queryInput m F c) acceptance = some (Q r m F c) at ha
    simpa [hq] using ha
  obtain ⟨failures,hf'⟩ := firstFail_complete r m F hf
  have he := memberBatch_sound _ _ _ _ hm
  have hperm' : permit L (fun _ j => bs[j]?.getD false) r m = true := by
    rw [← PCMChecker.permit_local_eq L S (fun _ j => bs[j]?.getD false) _ _ (fun j hj => (he j hj).symm)]
    exact hperm
  let p : Payload := ⟨List.replicate r true,members,acceptance,failures,c⟩
  refine ⟨encodePayload p,?_⟩
  simp [R,PCMCheckerWord.decodePayload_complete,checker,p,unary,hm,ha',hf',hperm']

#print axioms memberAux_sound
#print axioms memberAux_complete
#print axioms memberBatch_sound
#print axioms memberBatch_complete
#print axioms failAux_sound
#print axioms failAux_complete
#print axioms firstFail_sound
#print axioms firstFail_complete
#print axioms checker_sound
#print axioms R_sound
#print axioms R_complete
end ATG.PaperII.PCMClockedChecker
