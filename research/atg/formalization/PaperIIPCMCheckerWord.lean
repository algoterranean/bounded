import PaperIIPCMChecker
import PaperIIConePack

/-! Single literal marked word encoding the whole PCM negative
certificate (not a trusted tuple or hidden record reference).
Each subrecord is length-delimited and roundtrips by actual decoding. -/
namespace ATG.PaperII.PCMCheckerWord
open PCMNativeCert PCMChecker PCMBatch ConePack PCMFinite

def encodeCert (c : Cert) : Word :=
  encode [c.time,c.degree,c.trace,encode c.clock]

def decodeCert (w : Word) : Option Cert := do
  match ← decode w with
  | [t,d,z,clock] => do
    let cs ← decode clock
    some ⟨t,d,z,cs⟩
  | _ => none

theorem decodeCert_complete (c : Cert) : decodeCert (encodeCert c) = some c := by
  cases c
  simp [encodeCert,decodeCert,decode_complete,Bind.bind,Option.bind]

def decodeCertList : List Word → Option (List Cert)
  | [] => some []
  | w::ws => do
    let c ← decodeCert w
    let cs ← decodeCertList ws
    some (c::cs)

theorem decodeCertList_complete (cs : List Cert) :
    decodeCertList (cs.map encodeCert) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [decodeCertList,decodeCert_complete,ih,Bind.bind,Option.bind]

def encodePayload (p : Payload) : Word :=
  encode [p.ordinal,encode (p.members.map encodeCert),encodeCert p.acceptance,
    encode (p.failures.map encodeCert),p.baseCert]

def decodePayload (w : Word) : Option Payload := do
  match ← decode w with
  | [r,a,b,c,raw] => do
    let members ← decode a
    let members ← decodeCertList members
    let acceptance ← decodeCert b
    let failures ← decode c
    let failures ← decodeCertList failures
    some ⟨r,members,acceptance,failures,raw⟩
  | _ => none

theorem decodePayload_complete (p : Payload) : decodePayload (encodePayload p) = some p := by
  cases p
  simp [encodePayload,decodePayload,decode_complete,decodeCertList_complete,
    decodeCert_complete,Bind.bind,Option.bind]

variable {C : Nat → Nat → Nat → Prop} {b : Nat → Nat → Option Nat}
variable (L : Events C b)
variable (SCode QCode HCode : Nat → Word)
variable (SDeg QDeg HDeg : Nat → Nat)

def R (m : Nat) (F w : Word) : Bool :=
  match decodePayload w with
  | none => false
  | some p => checker L SCode QCode HCode SDeg QDeg HDeg m F p

theorem R_pack_exact (m : Nat) (F : Word) (p : Payload) :
    R L SCode QCode HCode SDeg QDeg HDeg m F (encodePayload p) =
      checker L SCode QCode HCode SDeg QDeg HDeg m F p := by
  simp [R,decodePayload_complete]

theorem R_sound (S : Nat → Nat → Bool)
    (Q : Nat → Nat → Word → Word → Bool) (H : Nat → Nat → Word)
    (membershipExact : ∀ r j c v,
      suppliedDecision (SCode r) (unaryInput j) (SDeg r) c = some v → S r j = v)
    (acceptanceExact : ∀ r m F base c,
      suppliedDecision (QCode r) (queryInput m F base) (QDeg r) c = some true →
        Q r m F base = true)
    (witnessExact : ∀ j m c w,
      suppliedSearch (HCode j) (unaryInput m) (HDeg j) c = some w → H j m = w)
    (m : Nat) (F w : Word)
    (hc : R L SCode QCode HCode SDeg QDeg HDeg m F w = true) :
    ∃ r c, permit L S r m = true ∧ Q r m F c = true ∧
      ∀ j, j < r → RawParser.verify F (H j m) = false := by
  unfold R at hc
  split at hc
  · contradiction
  · exact checker_sound L SCode QCode HCode SDeg QDeg HDeg S Q H
      membershipExact acceptanceExact witnessExact _ _ _ hc

/-- Exact assembly from the genuine complete finite history batches;
no extra hidden semantic certificate is supplied. This is the literal
completeness direction needed after fixed-spec trace production. -/
theorem R_complete_assembled (S : Nat → Nat → Bool)
    (m r : Nat) (F base : Word) (members failures : List Cert)
    (acceptance : Cert) (bs : List Bool)
    (membershipExact : ∀ j c v,
      suppliedDecision (SCode r) (unaryInput j) (SDeg r) c = some v → S r j = v)
    (hpermit : permit L S r m = true)
    (hmembers : memberBatch (SCode r) (SDeg r) m members = some bs)
    (haccept : suppliedDecision (QCode r) (queryInput m F base) (QDeg r) acceptance = some true)
    (hfail : firstFailures HCode HDeg r m F failures = true) :
    ∃ w, R L SCode QCode HCode SDeg QDeg HDeg m F w = true := by
  let p : Payload := ⟨List.replicate r true,members,acceptance,failures,base⟩
  obtain ⟨_,_,he⟩ := memberBatch_sound _ _ _ _ _ hmembers
  have heq : ∀ j, j ≤ m → S r j = bs[j]?.getD false := by
    intro j hj
    obtain ⟨c,v,_,hv,hc⟩ := he j hj
    rw [hv]
    exact membershipExact _ _ _ hc
  have hp : permit L (fun _ j => bs[j]?.getD false) r m = true := by
    rw [←permit_local_eq L S (fun _ j => bs[j]?.getD false) r m heq]
    exact hpermit
  refine ⟨encodePayload p,?_⟩
  rw [R_pack_exact]
  simp [checker,p,unary,hmembers,haccept,hfail,hp]

#print axioms decodeCert_complete
#print axioms decodeCertList_complete
#print axioms decodePayload_complete
#print axioms R_pack_exact
#print axioms R_sound
#print axioms R_complete_assembled
end ATG.PaperII.PCMCheckerWord
