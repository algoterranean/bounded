import GuardedCompactNonfinite
import GuardedEffectiveCuts

/-! Exact effectivity probes for the actual finite irredundant
mixed-prime meets of Rev941. The fixed isolating rational disjunct
is chosen separately for each real coordinate; no uniform recovery
of these separating constants from unknown endpoints is assumed. -/
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedDualPrograms ATG.PaperIIICatalan
noncomputable section

def pairedGrant (p q a d b e : Nat) : FullFormula :=
  disjunction [universalClose (guardedNativeGrant a d p),
    universalClose (guardedNativeGrant b e q)]

theorem pairedGrantCode_prim (p q b e : Nat) :
    Primrec (fun ad : Nat×Nat=>godelFull (pairedGrant p q ad.1 ad.2 b e)) := by
  exact (tag2_prim 4).comp (closedProbe_prim p)
    (Primrec.const (tag2 4 (godelFull (universalClose (guardedNativeGrant b e q))) (godelFull .falsum)))

def pairedProbeSearch (c : Nat.Partrec.Code) (p q b e : Nat) (ad : Nat×Nat) (j : Nat) : Option Nat :=
  if Nat.Partrec.Code.evaln j.unpair.1 c j.unpair.2=
    some (godelFull (pairedGrant p q ad.1 ad.2 b e)) then some 0 else none

theorem pairedProbeSearch_prim (c : Nat.Partrec.Code) (p q b e : Nat) :
    Primrec₂ (pairedProbeSearch c p q b e) := by
  have h₁ : Primrec (fun x : (Nat×Nat)×Nat=>x.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have h₂ : Primrec (fun x : (Nat×Nat)×Nat=>x.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have he : Primrec (fun x : (Nat×Nat)×Nat=>Nat.Partrec.Code.evaln x.2.unpair.1 c x.2.unpair.2) :=
    Nat.Partrec.Code.primrec_evaln.comp ((h₁.pair (Primrec.const c)).pair h₂)
  have hg : Primrec (fun x : (Nat×Nat)×Nat=>some (godelFull (pairedGrant p q x.1.1 x.1.2 b e))) :=
    Primrec.option_some.comp ((pairedGrantCode_prim p q b e).comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp he hg) (Primrec.const _) (Primrec.const _)

theorem pairedProbeSearch_dom (c : Nat.Partrec.Code) (p q b e : Nat) (ad : Nat×Nat) :
    (Nat.rfindOpt (pairedProbeSearch c p q b e ad)).Dom ↔
    ∃ n,godelFull (pairedGrant p q ad.1 ad.2 b e)∈c.eval n := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨j,v,hv⟩
    unfold pairedProbeSearch at hv
    split at hv
    · rename_i he
      refine ⟨j.unpair.2,?_⟩
      exact Nat.Partrec.Code.evaln_complete.mpr ⟨j.unpair.1,by simp [he]⟩
    · simp at hv
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩:=Nat.Partrec.Code.evaln_complete.mp hn
    refine ⟨Nat.pair k n,0,?_⟩
    have he : Nat.Partrec.Code.evaln k c n=some (godelFull (pairedGrant p q ad.1 ad.2 b e)) := hk
    simp [pairedProbeSearch,Nat.unpair_pair,he]

theorem mixedPoint_pairedGrant (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u : ResourcePoint) (hu : properPoint u)
    (a d b e : Nat) (ha : 0 < a) (had : a < d) (hb : 0 < b) (hbe : b < e) :
    mixedPointTheory p q u (pairedGrant p q a d b e) ↔ rate a d < u.1 ∨ rate b e < u.2 := by
  let L : List SideProbe := [(false,⟨0,a,d,ha,had⟩),(true,⟨0,b,e,hb,hbe⟩)]
  have h:pairedGrant p q a d b e=disjunction (L.map (sideGrant p q)) := by
    simp [pairedGrant,L,sideGrant,Probe.sentence]
  rw [h,mixedPoint_clause p q hpq u hu]
  simp [L,probeRegion,sideAdmitted,Probe.rate]

theorem mixedPoint_pairedGrant_swap (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u : ResourcePoint) (hu : properPoint u)
    (a d b e : Nat) (ha : 0 < a) (had : a < d) (hb : 0 < b) (hbe : b < e) :
    mixedPointTheory p q u (pairedGrant q p a d b e) ↔ rate a d < u.2 ∨ rate b e < u.1 := by
  let L : List SideProbe := [(true,⟨0,a,d,ha,had⟩),(false,⟨0,b,e,hb,hbe⟩)]
  have h:pairedGrant q p a d b e=disjunction (L.map (sideGrant p q)) := by
    simp [pairedGrant,L,sideGrant,Probe.sentence]
  rw [h,mixedPoint_clause p q hpq u hu]
  simp [L,probeRegion,sideAdmitted,Probe.rate]

/-- A fixed rational opposite-axis separating disjunct isolates the
chosen coordinate, exactly including equality negatives. -/
theorem isolated_first_clause (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin n→ResourcePoint) (hu : ∀ i,properPoint (u i))
    (hs : Monotone (fun i=>(u i).1)) (j : Fin n)
    (b e : Nat) (hb : 0 < b) (hbe : b < e)
    (hiso : ∀ i,rate b e < (u i).2↔i  <  j) (a d : Nat) (ha:0 < a) (had:a < d) :
    compactCommon p q (Set.range u) (pairedGrant p q a d b e)↔rate a d < (u j).1 := by
  unfold compactCommon
  constructor
  · intro h
    have hj:= (mixedPoint_pairedGrant p q hpq (u j) (hu j) a d b e ha had hb hbe).mp
      (h _ ⟨j,rfl⟩)
    rcases hj with h|h
    · exact h
    · exact (lt_irrefl j ((hiso j).mp h)).elim
  · intro h v hv
    obtain ⟨i,rfl⟩:=hv
    apply (mixedPoint_pairedGrant p q hpq (u i) (hu i) a d b e ha had hb hbe).mpr
    by_cases hi:i  <  j
    · exact Or.inr ((hiso i).mpr hi)
    · exact Or.inl (h.trans_le (hs (le_of_not_gt hi)))

theorem isolated_second_clause (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin n→ResourcePoint) (hu : ∀ i,properPoint (u i))
    (ht : Antitone (fun i=>(u i).2)) (j : Fin n)
    (b e : Nat) (hb : 0 < b) (hbe : b < e)
    (hiso : ∀ i,rate b e < (u i).1↔j  <  i) (a d : Nat) (ha:0 < a) (had:a < d) :
    compactCommon p q (Set.range u) (pairedGrant q p a d b e)↔rate a d < (u j).2 := by
  unfold compactCommon
  constructor
  · intro h
    have hj:= (mixedPoint_pairedGrant_swap p q hpq (u j) (hu j) a d b e ha had hb hbe).mp
      (h _ ⟨j,rfl⟩)
    rcases hj with h|h
    · exact h
    · exact (lt_irrefl j ((hiso j).mp h)).elim
  · intro h v hv
    obtain ⟨i,rfl⟩:=hv
    apply (mixedPoint_pairedGrant_swap p q hpq (u i) (hu i) a d b e ha had hb hbe).mpr
    by_cases hi:j  <  i
    · exact Or.inr ((hiso i).mpr hi)
    · exact Or.inl (h.trans_le (ht (le_of_not_gt hi)))

/-- Concrete isolating threshold for every index, including first and
last, with strict proper source endpoints. -/
theorem first_isolator {n : Nat} (u : Fin n→ResourcePoint)
    (hu : ∀ i,0 < (u i).2 ∧ (u i).2 < 1)
    (ht : StrictAnti (fun i=>(u i).2)) (j : Fin n) :
    ∃ b e : Nat,0 < b ∧ b < e ∧ ∀ i,rate b e < (u i).2↔i  <  j := by
  by_cases hj:j.val=0
  · obtain ⟨b,e,hb,he,hbe,hlo,hhi⟩:=exists_rate_between (hu j).1.le (hu j).2 le_rfl
    refine ⟨b,e,hb,hbe,fun i=>?_⟩
    have hji:j  ≤  i := by change j.val ≤ i.val; omega
    have hNo : ¬i  <  j := not_lt_of_ge hji
    have hNo' : ¬rate b e < (u i).2 := not_lt_of_ge ((ht.antitone hji).trans hlo.le)
    simp [hNo,hNo']
  · let k : Fin n := ⟨j.val-1,by omega⟩
    have hkj:k  <  j := by change j.val-1 < j.val;omega
    obtain ⟨b,e,hb,he,hbe,hlo,hhi⟩:=exists_rate_between (hu j).1.le (ht hkj) (hu k).2.le
    refine ⟨b,e,hb,hbe,fun i=>?_⟩
    constructor
    · intro hi
      by_contra! hji
      exact (not_lt_of_ge ((ht.antitone hji).trans hlo.le)) hi
    · intro hi
      have hik:i  ≤  k := by change i.val ≤ j.val-1; exact Nat.le_sub_one_of_lt hi
      exact hhi.trans_le (ht.antitone hik)

theorem second_isolator {n : Nat} (u : Fin n→ResourcePoint)
    (hu : ∀ i,0 < (u i).1 ∧ (u i).1 < 1)
    (hs : StrictMono (fun i=>(u i).1)) (j : Fin n) :
    ∃ b e : Nat,0 < b ∧ b < e ∧ ∀ i,rate b e < (u i).1↔j  <  i := by
  by_cases hj:j.val+1=n
  · obtain ⟨b,e,hb,he,hbe,hlo,hhi⟩:=exists_rate_between (hu j).1.le (hu j).2 le_rfl
    refine ⟨b,e,hb,hbe,fun i=>?_⟩
    have hij:i  ≤  j := by change i.val ≤ j.val; have:=i.isLt;omega
    have hNo : ¬j  <  i := not_lt_of_ge hij
    have hNo' : ¬rate b e < (u i).1 := not_lt_of_ge ((hs.monotone hij).trans hlo.le)
    simp [hNo,hNo']
  · let k : Fin n := ⟨j.val+1,by have:=j.isLt;omega⟩
    have hjk:j  <  k := by change j.val < j.val+1;omega
    obtain ⟨b,e,hb,he,hbe,hlo,hhi⟩:=exists_rate_between (hu j).1.le (hs hjk) (hu k).2.le
    refine ⟨b,e,hb,hbe,fun i=>?_⟩
    constructor
    · intro hi
      by_contra! hij
      exact (not_lt_of_ge ((hs.monotone hij).trans hlo.le)) hi
    · intro hi
      have hki:k  ≤  i := by change j.val+1 ≤ i.val; exact Nat.succ_le_of_lt hi
      exact hhi.trans_le (hs.monotone hki)

/-- All individual finite irredundant coordinates are left-c.e. if
the exact common literal theorem set is c.e., not merely its two
coordinatewise minima. Strictly increasing s and decreasing t. -/
theorem finite_antichain_cuts_recov (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin n→ResourcePoint)
    (hu : ∀ i,0 < (u i).1 ∧ 0 < (u i).2 ∧ (u i).1 < 1 ∧ (u i).2 < 1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2))
    (hc : GodelEnumerable (compactCommon p q (Set.range u))) :
    ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 := by
  obtain ⟨c,hc⟩:=hc
  have hproper : ∀ i,properPoint (u i) := fun i=>⟨(hu i).1,(hu i).2.1,(hu i).2.2.1.le,(hu i).2.2.2.le⟩
  intro j
  obtain ⟨b,e,hb,hbe,hiso⟩:=first_isolator u (fun i=>⟨(hu i).2.1,(hu i).2.2.2⟩) ht j
  obtain ⟨b',e',hb',hbe',hiso'⟩:=second_isolator u (fun i=>⟨(hu i).1,(hu i).2.2.1⟩) hs j
  constructor
  · refine ⟨fun ad=>Nat.rfindOpt (pairedProbeSearch c p q b e ad),
      Partrec.rfindOpt (pairedProbeSearch_prim c p q b e).to_comp,?_⟩
    intro a d ha had
    change (Nat.rfindOpt (pairedProbeSearch c p q b e (a,d))).Dom↔_
    rw [pairedProbeSearch_dom,←hc]
    exact isolated_first_clause p q hpq u hproper hs.monotone j b e hb hbe hiso a d ha had
  · refine ⟨fun ad=>Nat.rfindOpt (pairedProbeSearch c q p b' e' ad),
      Partrec.rfindOpt (pairedProbeSearch_prim c q p b' e').to_comp,?_⟩
    intro a d ha had
    change (Nat.rfindOpt (pairedProbeSearch c q p b' e' (a,d))).Dom↔_
    rw [pairedProbeSearch_dom,←hc]
    exact isolated_second_clause p q hpq u hproper ht.antitone j b' e' hb' hbe' hiso' a d ha had

#print axioms pairedGrantCode_prim
#print axioms pairedProbeSearch_prim
#print axioms pairedProbeSearch_dom
#print axioms mixedPoint_pairedGrant
#print axioms mixedPoint_pairedGrant_swap
#print axioms isolated_first_clause
#print axioms isolated_second_clause
#print axioms first_isolator
#print axioms second_isolator
#print axioms finite_antichain_cuts_recov
end
end ATG.GuardedResourcePrograms
