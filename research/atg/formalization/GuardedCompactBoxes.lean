import GuardedCompactJoins
import GuardedEffectivePresentation
import Mathlib.Topology.Order.Compact

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms
open ATG.PaperIIICatalan ATGPaperIII Set
noncomputable section

abbrev BoxCode := (Nat×Nat)×(Nat×Nat)
def boxX (r : BoxCode) : ℝ := rate r.1.1 r.1.2
def boxY (r : BoxCode) : ℝ := rate r.2.1 r.2.2
def validBox (r : BoxCode) : Prop :=
  0<r.1.1 ∧ r.1.1≤r.1.2 ∧ 0<r.2.1 ∧ r.2.1≤r.2.2
def properBox (r : BoxCode) : Prop :=
  0<r.1.1 ∧ r.1.1<r.1.2 ∧ 0<r.2.1 ∧ r.2.1<r.2.2

def closedLower (r : BoxCode) : Set ResourcePoint := {u|u.1≤boxX r ∧ u.2≤boxY r}
def openLower (r : BoxCode) : Set ResourcePoint := {u|u.1<boxX r ∧ u.2<boxY r}
def boxAvoid (A : Set ResourcePoint) (r : BoxCode) : Prop :=
  ∀ u∈A,boxX r<u.1 ∨ boxY r<u.2

theorem boxAvoid_iff (A : Set ResourcePoint) (r : BoxCode) :
    boxAvoid A r ↔ A∩closedLower r=∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hu,h1,h2⟩
    exact (h u hu).elim (not_lt_of_ge h1) (not_lt_of_ge h2)
  · intro h u hu
    by_contra! he
    have hh : u∈A∩closedLower r := ⟨hu,he⟩
    rw [h] at hh
    exact hh

def firstBoxGrant (p : Nat) (a d : Nat) : FullFormula :=
  universalClose (guardedNativeGrant a d p)

def boxFormula (p q : Nat) (r : BoxCode) : FullFormula :=
  disjunction ((if r.1.1<r.1.2 then [firstBoxGrant p r.1.1 r.1.2] else [])++
    (if r.2.1<r.2.2 then [firstBoxGrant q r.2.1 r.2.2] else []))

theorem rate_self_one {a : Nat} (ha : 0<a) : rate a a=1 := by
  unfold rate
  apply div_self
  exact_mod_cast ha.ne'

theorem mixedPoint_box (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (u : ResourcePoint) (hu : properPoint u) (r : BoxCode) (hr : validBox r) :
    mixedPointTheory p q u (boxFormula p q r) ↔ boxX r<u.1 ∨ boxY r<u.2 := by
  rcases r with ⟨⟨a,d⟩,c,e⟩
  change 0<a ∧ a≤d ∧ 0<c ∧ c≤e at hr
  obtain ⟨ha,had,hc,hce⟩:=hr
  by_cases h₁ : a<d
  · by_cases h₂ : c<e
    · let x : SideProbe := (false,⟨0,a,d,ha,h₁⟩)
      let y : SideProbe := (true,⟨0,c,e,hc,h₂⟩)
      have he : boxFormula p q ((a,d),c,e)=disjunction ([x,y].map (sideGrant p q)) := by
        simp [boxFormula,h₁,h₂,x,y,sideGrant,Probe.sentence,firstBoxGrant]
      rw [he,mixedPoint_clause p q hpq u hu]
      simp [x,y,probeRegion,sideAdmitted,Probe.rate,boxX,boxY]
    · have heq : c=e := by omega
      let x : SideProbe := (false,⟨0,a,d,ha,h₁⟩)
      have he : boxFormula p q ((a,d),c,e)=disjunction ([x].map (sideGrant p q)) := by
        simp [boxFormula,h₁,h₂,x,sideGrant,Probe.sentence,firstBoxGrant]
      rw [he,mixedPoint_clause p q hpq u hu]
      simp [x,probeRegion,sideAdmitted,Probe.rate,boxX,boxY,←heq,rate_self_one hc,
        not_lt_of_ge hu.2.2.2]
  · have heq : a=d := by omega
    by_cases h₂ : c<e
    · let y : SideProbe := (true,⟨0,c,e,hc,h₂⟩)
      have he : boxFormula p q ((a,d),c,e)=disjunction ([y].map (sideGrant p q)) := by
        simp [boxFormula,h₁,h₂,y,sideGrant,Probe.sentence,firstBoxGrant]
      rw [he,mixedPoint_clause p q hpq u hu]
      simp [y,probeRegion,sideAdmitted,Probe.rate,boxX,boxY,←heq,rate_self_one ha,
        not_lt_of_ge hu.2.2.1]
    · have heq' : c=e := by omega
      have he : boxFormula p q ((a,d),c,e)=disjunction (([] : List SideProbe).map (sideGrant p q)) := by
        simp [boxFormula,h₁,h₂]
      rw [he,mixedPoint_clause p q hpq u hu]
      simp [boxX,boxY,←heq,←heq',rate_self_one ha,rate_self_one hc,
        not_lt_of_ge hu.2.2.1,not_lt_of_ge hu.2.2.2]

theorem compactCommon_box (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : ∀ u∈A,properPoint u) (r : BoxCode) (hr : validBox r) :
    compactCommon p q A (boxFormula p q r) ↔ boxAvoid A r := by
  constructor
  · intro h u hu
    exact (mixedPoint_box p q hpq u (hA u hu) r hr).mp (h u hu)
  · intro h u hu
    exact (mixedPoint_box p q hpq u (hA u hu) r hr).mpr (h u hu)

theorem boxFormula_code_prim (p q : Nat) :
    Primrec (fun r : BoxCode=>godelFull (boxFormula p q r)) := by
  have hp := (closedProbe_prim p).comp (Primrec.fst : Primrec (@Prod.fst (Nat×Nat) (Nat×Nat)))
  have hq := (closedProbe_prim q).comp (Primrec.snd : Primrec (@Prod.snd (Nat×Nat) (Nat×Nat)))
  have hl : PrimrecPred (fun r : BoxCode=>r.1.1<r.1.2) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hr : PrimrecPred (fun r : BoxCode=>r.2.1<r.2.2) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  let htail := Primrec.ite hr ((tag2_prim 4).comp hq (Primrec.const (godelFull .falsum))) (Primrec.const (godelFull .falsum))
  apply (Primrec.ite hl ((tag2_prim 4).comp hp htail) htail).of_eq
  intro r
  by_cases h1 : r.1.1<r.1.2 <;> by_cases h2 : r.2.1<r.2.2 <;>
    simp [boxFormula,firstBoxGrant,disjunction,godelFull,h1,h2,htail]

def boxSearch (c : Nat.Partrec.Code) (p q : Nat) (r : BoxCode) (j : Nat) : Option Nat :=
  if Nat.Partrec.Code.evaln j.unpair.1 c j.unpair.2=some (godelFull (boxFormula p q r))
  then some 0 else none

theorem boxSearch_prim (c : Nat.Partrec.Code) (p q : Nat) : Primrec₂ (boxSearch c p q) := by
  have h₁ : Primrec (fun x : BoxCode×Nat=>x.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have h₂ : Primrec (fun x : BoxCode×Nat=>x.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have he := Nat.Partrec.Code.primrec_evaln.comp ((h₁.pair (Primrec.const c)).pair h₂)
  have hg := Primrec.option_some.comp ((boxFormula_code_prim p q).comp
    (Primrec.fst : Primrec (@Prod.fst BoxCode Nat)))
  exact Primrec.ite (Primrec.eq.comp he hg) (Primrec.const _) (Primrec.const _)

theorem boxSearch_dom (c : Nat.Partrec.Code) (p q : Nat) (r : BoxCode) :
    (Nat.rfindOpt (boxSearch c p q r)).Dom ↔ ∃ n,godelFull (boxFormula p q r)∈c.eval n := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨j,v,hv⟩
    unfold boxSearch at hv
    split at hv
    · rename_i he
      exact ⟨j.unpair.2,Nat.Partrec.Code.evaln_complete.mpr ⟨j.unpair.1,he⟩⟩
    · simp at hv
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩:=Nat.Partrec.Code.evaln_complete.mp hn
    have he : Nat.Partrec.Code.evaln k c n=some (godelFull (boxFormula p q r)) := hk
    exact ⟨Nat.pair k n,0,by simp [boxSearch,Nat.unpair_pair,he]⟩

def CEBoxAvoid (A : Set ResourcePoint) : Prop :=
  ∃ f : BoxCode→.Nat,Partrec f ∧ ∀ r,validBox r→((f r).Dom ↔ boxAvoid A r)

/-- Recover c.e. exact forbidden closed lower boxes from a genuine c.e.
    theorem-code enumeration of the actual compact common theory. -/
theorem common_enumeration_recovers_boxes (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : ∀ u∈A,properPoint u)
    (h : GodelEnumerable (compactCommon p q A)) : CEBoxAvoid A := by
  obtain ⟨c,hc⟩:=h
  refine ⟨fun r=>Nat.rfindOpt (boxSearch c p q r),
    Partrec.rfindOpt (boxSearch_prim c p q).to_comp,?_⟩
  intro r hr
  rw [boxSearch_dom,←hc,compactCommon_box p q hpq A hA r hr]

/-- A compact relative upper set has an open lower-box separation at
    every exterior point of the proper rectangle with upper endpoints
    strictly below one. This proves the topological coverage, not an
    assumed separation between different models. -/
theorem compact_box_separation (Q A : Set ResourcePoint) (hA : IsCompact A) (hAn : A.Nonempty)
    (hU : relativeUpper Q A)
    (v : ResourcePoint) (hvQ : v∈Q) (hv : v∉A)
    (hvP : properPoint v) (hv1 : v.1<1) (hv2 : v.2<1) :
    ∃ r : BoxCode,properBox r ∧ v∈openLower r ∧ boxAvoid A r := by
  let f : ResourcePoint→ℝ := fun u=>max (u.1-v.1) (u.2-v.2)
  have hf : Continuous f := (continuous_fst.sub continuous_const).max (continuous_snd.sub continuous_const)
  obtain ⟨m,hm,hmin⟩:=hA.exists_isMinOn hAn hf.continuousOn
  have hpos : 0<f m := by
    by_contra! hh
    have hm1 : m.1≤v.1 := by have h1: m.1-v.1≤f m := le_max_left ..; linarith
    have hm2 : m.2≤v.2 := by have h2: m.2-v.2≤f m := le_max_right ..; linarith
    exact hv (hU.2 m hm v hvQ ⟨hm1,hm2⟩)
  have h₁ : v.1<min 1 (v.1+f m) := lt_min hv1 (by linarith)
  have h₂ : v.2<min 1 (v.2+f m) := lt_min hv2 (by linarith)
  obtain ⟨a,d,ha,hd,had,hva,ha'⟩:=exists_rate_between hvP.1.le h₁ (min_le_left ..)
  obtain ⟨b,e,hb,he,hbe,hvb,hb'⟩:=exists_rate_between hvP.2.1.le h₂ (min_le_left ..)
  refine ⟨((a,d),b,e),⟨ha,had,hb,hbe⟩,⟨hva,hvb⟩,?_⟩
  intro u hu
  have hfm : f m≤f u := hmin hu
  have hax : rate a d<v.1+f m := ha'.trans_le (min_le_right ..)
  have hbx : rate b e<v.2+f m := hb'.trans_le (min_le_right ..)
  change rate a d<u.1 ∨ rate b e<u.2
  by_contra! hbad
  have hlow : f u<f m := max_lt (by linarith [hbad.1]) (by linarith [hbad.2])
  exact (not_lt_of_ge hfm) hlow

/-- Negative information as an effectively enumerable family of proper
    rational open lower boxes covering the relative complement. -/
def CEOpenLowerCover (Q A : Set ResourcePoint) : Prop :=
  ∃ f : BoxCode→.Nat,Partrec f ∧ ∀ v∈Q,
    (v∉A ↔ ∃ r,properBox r ∧ (f r).Dom ∧ v∈openLower r)

theorem CEBoxAvoid_open_cover (Q A : Set ResourcePoint) (hA : IsCompact A) (hAn : A.Nonempty)
    (hU : relativeUpper Q A)
    (hP : ∀ v∈Q,properPoint v ∧ v.1<1 ∧ v.2<1)
    (h : CEBoxAvoid A) : CEOpenLowerCover Q A := by
  obtain ⟨f,hf,hf'⟩:=h
  refine ⟨f,hf,?_⟩
  intro v hv
  constructor
  · intro hnot
    obtain ⟨r,hr,hu,hbad⟩:=compact_box_separation Q A hA hAn hU v hv hnot
      (hP v hv).1 (hP v hv).2.1 (hP v hv).2.2
    exact ⟨r,hr,(hf' r ⟨hr.1,hr.2.1.le,hr.2.2.1,hr.2.2.2.le⟩).mpr hbad,hu⟩
  · rintro ⟨r,hr,hdom,hv'⟩ hmem
    have hbad := (hf' r ⟨hr.1,hr.2.1.le,hr.2.2.1,hr.2.2.2.le⟩).mp hdom
    exact (hbad v hmem).elim (fun hh=>not_lt_of_ge hv'.1.le hh) (fun hh=>not_lt_of_ge hv'.2.le hh)

theorem common_enumeration_open_cover (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (Q A : Set ResourcePoint) (hA : IsCompact A) (hAn : A.Nonempty)
    (hU : relativeUpper Q A) (hP : ∀ v∈Q,properPoint v ∧ v.1<1 ∧ v.2<1)
    (h : GodelEnumerable (compactCommon p q A)) : CEOpenLowerCover Q A :=
  CEBoxAvoid_open_cover Q A hA hAn hU hP
    (common_enumeration_recovers_boxes p q hpq A (fun u hu=>(hP u (hU.1 hu)).1) h)

#print axioms boxAvoid_iff
#print axioms mixedPoint_box
#print axioms compactCommon_box
#print axioms boxFormula_code_prim
#print axioms boxSearch_prim
#print axioms boxSearch_dom
#print axioms common_enumeration_recovers_boxes
#print axioms compact_box_separation
#print axioms CEBoxAvoid_open_cover
#print axioms common_enumeration_open_cover
end
end ATG.GuardedResourcePrograms
