import PaperIIPCMBatch

/-! Actual PCM checker from the preceding complete literal native
certificate batches. The remaining external interfaces are the fixed
elementary learner's Events (actual bounded prefix), exact code
enumeration, and equality of actual first terminal meanings with
S,Q,h. This module does not assume ordinary UNSAT soundness. -/
namespace ATG.PaperII.PCMChecker
open PaperI.Native PCMNativeCert PCMBatch PCMFinite

structure Payload where
  ordinal : Word
  members : List Cert
  acceptance : Cert
  failures : List Cert
  baseCert : Word

def queryInput (m : Nat) (F c : Word) : Word :=
  RawParser.pairEncode (List.replicate m true) (RawParser.pairEncode F c)

variable {C : Nat → Nat → Nat → Prop} {b : Nat → Nat → Option Nat}
variable (L : Events C b)
variable (SCode QCode HCode : Nat → Word)
variable (SDeg QDeg HDeg : Nat → Nat)

def checker (m : Nat) (F : Word) (p : Payload) : Bool :=
  let r := p.ordinal.length
  if unary p.ordinal then
    match memberBatch (SCode r) (SDeg r) m p.members with
    | none => false
    | some bs =>
      permit L (fun _ j => bs[j]?.getD false) r m &&
      (suppliedDecision (QCode r) (queryInput m F p.baseCert) (QDeg r) p.acceptance == some true) &&
      firstFailures HCode HDeg r m F p.failures
  else false

theorem permit_local_eq (S S' : Nat → Nat → Bool) (r m : Nat)
    (h : ∀ j, j ≤ m → S r j = S' r j) :
    permit L S r m = permit L S' r m := by
  apply Bool.eq_iff_iff.mpr
  rw [permit_iff,permit_iff]
  constructor
  · rintro ⟨he,hf,hm,hprior⟩
    refine ⟨he,hf,?_,?_⟩
    · simpa [← h m (by omega)] using hm
    · intro j hj hj'
      exact hprior j hj (by change S r j = true; rw [h j (by omega)]; exact hj')
  · rintro ⟨he,hf,hm,hprior⟩
    refine ⟨he,hf,?_,?_⟩
    · simpa [h m (by omega)] using hm
    · intro j hj hj'
      exact hprior j hj (by change S' r j = true; rw [← h j (by omega)]; exact hj')

theorem checker_sound (S : Nat → Nat → Bool)
    (Q : Nat → Nat → Word → Word → Bool) (H : Nat → Nat → Word)
    (membershipExact : ∀ r j c v,
      suppliedDecision (SCode r) (unaryInput j) (SDeg r) c = some v → S r j = v)
    (acceptanceExact : ∀ r m F base c,
      suppliedDecision (QCode r) (queryInput m F base) (QDeg r) c = some true →
        Q r m F base = true)
    (witnessExact : ∀ j m c w,
      suppliedSearch (HCode j) (unaryInput m) (HDeg j) c = some w → H j m = w)
    (m : Nat) (F : Word) (p : Payload)
    (hc : checker L SCode QCode HCode SDeg QDeg HDeg m F p = true) :
    ∃ r c, permit L S r m = true ∧ Q r m F c = true ∧
       ∀ j, j < r → RawParser.verify F (H j m) = false := by
  unfold checker at hc
  by_cases hu : unary p.ordinal = true
  · simp [hu] at hc
    cases hb : memberBatch (SCode p.ordinal.length) (SDeg p.ordinal.length) m p.members with
    | none => simp [hb] at hc
    | some bs =>
      simp [hb] at hc
      obtain ⟨⟨hp,hq⟩,hh⟩ := hc
      obtain ⟨_,_,he⟩ := memberBatch_sound _ _ _ _ _ hb
      have heq : ∀ j, j ≤ m → S p.ordinal.length j = bs[j]?.getD false := by
        intro j hj
        obtain ⟨c,v,_,hv,hc⟩ := he j hj
        rw [hv]
        exact membershipExact _ _ _ _ hc
      refine ⟨p.ordinal.length,p.baseCert,?_,acceptanceExact _ _ _ _ _ hq,?_⟩
      · rw [permit_local_eq L S (fun _ j => bs[j]?.getD false) p.ordinal.length m heq]
        exact hp
      · intro j hj
        obtain ⟨c,w,_,hw,hv⟩ := firstFailures_sound _ _ _ _ _ _ hh j hj
        rw [witnessExact _ _ _ _ hw]
        exact hv
  · simp [hu] at hc

#print axioms permit_local_eq
#print axioms checker_sound
end ATG.PaperII.PCMChecker
