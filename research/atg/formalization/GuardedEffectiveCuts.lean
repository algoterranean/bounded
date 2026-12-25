import GuardedGodelCode

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Enumeration of actual theorem codes via a partial recursive function
    (using the explicit injective syntax code, not an oracle for formulas). -/
def GodelEnumerable (S : Theory) : Prop :=
  ∃ c : Nat.Partrec.Code,∀ z,S z↔∃ n,godelFull z∈c.eval n

/-- A strict positive proper rational cut is c.e. when its numerator/
    denominator representation has a partial-recursive semidecision. -/
def CEParetoCut (s : ℝ) : Prop :=
  ∃ f : (Nat×Nat)→.Nat,Partrec f ∧
    ∀ a d,0<a→a<d→((f (a,d)).Dom ↔ rate a d<s)

def probeSearch (c : Nat.Partrec.Code) (m : Nat) (ad : Nat×Nat) (j : Nat) : Option Nat :=
  if Nat.Partrec.Code.evaln j.unpair.1 c j.unpair.2=
    some (godelFull (universalClose (guardedNativeGrant ad.1 ad.2 m))) then some 0 else none

theorem probeSearch_prim (c : Nat.Partrec.Code) (m : Nat) : Primrec₂ (probeSearch c m) := by
  have h₁ : Primrec (fun x : (Nat×Nat)×Nat=>x.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have h₂ : Primrec (fun x : (Nat×Nat)×Nat=>x.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have he : Primrec (fun x : (Nat×Nat)×Nat=>Nat.Partrec.Code.evaln x.2.unpair.1 c x.2.unpair.2) :=
    Nat.Partrec.Code.primrec_evaln.comp ((h₁.pair (Primrec.const c)).pair h₂)
  have hg : Primrec (fun x : (Nat×Nat)×Nat=>some (godelFull (universalClose
      (guardedNativeGrant x.1.1 x.1.2 m)))) :=
    Primrec.option_some.comp ((closedProbe_prim m).comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp he hg) (Primrec.const _) (Primrec.const _)

theorem probeSearch_dom (c : Nat.Partrec.Code) (m : Nat) (ad : Nat×Nat) :
    (Nat.rfindOpt (probeSearch c m ad)).Dom ↔
    ∃ n,godelFull (universalClose (guardedNativeGrant ad.1 ad.2 m))∈c.eval n := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨j,v,hv⟩
    unfold probeSearch at hv
    split at hv
    · rename_i he
      refine ⟨j.unpair.2,?_⟩
      exact Nat.Partrec.Code.evaln_complete.mpr ⟨j.unpair.1,by simp [he]⟩
    · simp at hv
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩ := Nat.Partrec.Code.evaln_complete.mp hn
    refine ⟨Nat.pair k n,0,?_⟩
    have he : Nat.Partrec.Code.evaln k c n=some (godelFull (universalClose
      (guardedNativeGrant ad.1 ad.2 m))) := hk
    simp [probeSearch,Nat.unpair_pair,he]

/-- Exact left-c.e. recovery of both rational cuts from a c.e. enumeration
    of the actual closed syntactic theorem set. The probe generator and
    bounded universal enumeration search are concrete computable code. -/
theorem mixedClosed_enumeration_recovers_cuts (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t b : ℝ} (hs : 0<s) (ht : 0<t) (hs1 : s≤1) (ht1 : t≤1)
    (hbs : b≤s) (hbt : b≤t)
    (h : GodelEnumerable (closedTwoPrimeConsequences p q s t b)) :
    CEParetoCut s ∧ CEParetoCut t := by
  obtain ⟨c,hc⟩ := h
  have probe (m : Nat) (a d : Nat) :
      (Nat.rfindOpt (probeSearch c m (a,d))).Dom ↔
      Provable (closedTwoPrime p q s t b) (universalClose (guardedNativeGrant a d m)) := by
    rw [probeSearch_dom,←hc]
    exact ⟨fun h=>h.2,fun h=>⟨universalClose_closed _,h⟩⟩
  constructor
  · refine ⟨fun ad=>Nat.rfindOpt (probeSearch c p ad),
      Partrec.rfindOpt (probeSearch_prim c p).to_comp,?_⟩
    intro a d ha had
    have hd : 0<d := ha.trans had
    have hh := (closedTwoPrime_first_spectrum p q hpq 0 (t:=t) hs hs1 hbs ha hd had)
    have hh' : Provable (closedTwoPrime p q s t b) (universalClose (guardedNativeGrant a d p)) ↔
        rate a d<s := by simpa only [Nat.zero_add,pow_one] using hh
    exact (probe p a d).trans hh'
  · refine ⟨fun ad=>Nat.rfindOpt (probeSearch c q ad),
      Partrec.rfindOpt (probeSearch_prim c q).to_comp,?_⟩
    intro a d ha had
    have hd : 0<d := ha.trans had
    have hh := (closedTwoPrime_second_spectrum p q hpq 0 (s:=s) ht ht1 hbt ha hd had)
    have hh' : Provable (closedTwoPrime p q s t b) (universalClose (guardedNativeGrant a d q)) ↔
        rate a d<t := by simpa only [Nat.zero_add,pow_one] using hh
    exact (probe q a d).trans hh'

#print axioms probeSearch_prim
#print axioms probeSearch_dom
#print axioms mixedClosed_enumeration_recovers_cuts
end
end ATG.GuardedResourcePrograms
