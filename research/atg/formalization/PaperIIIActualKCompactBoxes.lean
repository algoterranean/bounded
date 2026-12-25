import PaperIIIActualKCompactFiber
import GuardedCompactEffective

set_option linter.unusedSimpArgs false
namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms ATGPaperIII ATG.PaperIIICatalan ATGPaperIIIInterpreterGrant
open ATGPaperIIIInterpreterSchedule
noncomputable section

def KBoxFormula (p:Nat) (r:BoxCode) : FullFormula :=
  disjunction ((if r.1.1<r.1.2 then [firstBoxGrant p r.1.1 r.1.2] else [])++
    (if r.2.1<r.2.2 then [universalClose (BGrant r.2.1 r.2.2)] else []))

def KBoxProbes (r:BoxCode) (hr:validBox r) : List KAtom :=
  (if r.1.1<r.1.2 then [(false,⟨0,r.1.1,r.1.2,hr.1,hr.2.1⟩)] else [])++
  (if r.2.1<r.2.2 then [(true,⟨0,r.2.1,r.2.2,hr.2.2.1,hr.2.2.2⟩)] else [])

theorem KBoxProbes_formula (p:Nat) (r:BoxCode) (hr:validBox r) :
    disjunction ((KBoxProbes r hr).map (KAtom.formula p))=KBoxFormula p r := by
  by_cases h1:r.1.1<r.1.2 <;> by_cases h2:r.2.1<r.2.2 <;>
    simp [KBoxProbes,KBoxFormula,KAtom.formula,WideProbe.Hsentence,WideProbe.Bsentence,firstBoxGrant,h1,h2]

theorem KBoxProbes_region (r:BoxCode) (hr:validBox r) (u:ResourcePoint) (hu:KProper u) :
    (boxX r<u.1 ∨ boxY r<u.2) ↔ ∃ a∈KBoxProbes r hr,u∈KProbeRegion a := by
  rcases r with ⟨⟨a,d⟩,⟨b,e⟩⟩
  simp only [validBox,Prod.fst,Prod.snd] at hr
  obtain ⟨ha,had,hb,hbe⟩:=hr
  by_cases h1:a<d
  · by_cases h2:b<e
    · simp [KBoxProbes,h1,h2,boxX,boxY,KProbeRegion,WideProbe.rate]
    · have he:b=e:=by omega
      simp [KBoxProbes,h1,h2,boxX,boxY,KProbeRegion,WideProbe.rate,←he,
        rate_self_one hb,not_lt_of_ge (hu.2.1.trans hu.2.2.le)]
  · have hd:a=d:=by omega
    by_cases h2:b<e
    · simp [KBoxProbes,h1,h2,boxX,boxY,KProbeRegion,WideProbe.rate,←hd,
        rate_self_one ha,not_lt_of_ge hu.2.2.le]
    · have he:b=e:=by omega
      simp [KBoxProbes,h1,h2,boxX,boxY,KProbeRegion,WideProbe.rate,←hd,←he,
        rate_self_one ha,rate_self_one hb,not_lt_of_ge hu.2.2.le,
        not_lt_of_ge (hu.2.1.trans hu.2.2.le)]

theorem KPoint_box (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u:ResourcePoint) (hu:KProper u) (r:BoxCode) (hr:validBox r) :
    KPointTheoryClosed p u (KBoxFormula p r) ↔ boxX r<u.1 ∨ boxY r<u.2 := by
  rw [←KBoxProbes_formula p r hr,KPointClosed_clause p q hpq u hu]
  exact (KBoxProbes_region r hr u hu).symm

theorem KCompact_box (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A:Set ResourcePoint) (hA:∀ u∈A,KProper u) (r:BoxCode) (hr:validBox r) :
    KCompactCommon p A (KBoxFormula p r) ↔ boxAvoid A r :=
  ⟨fun h u hu=>(KPoint_box p q hpq u (hA u hu) r hr).mp (h u hu),
    fun h u hu=>(KPoint_box p q hpq u (hA u hu) r hr).mpr (h u hu)⟩

def KAxisRep (L:List KAtom) (i:Bool) (r:Nat×Nat) : Prop :=
  0<r.1 ∧ r.1≤r.2 ∧
    ((r.1=r.2 ∧ ∀ z∈L,z.1≠i) ∨
     ∃ z∈L,z.1=i ∧ r=(z.2.a,z.2.d) ∧ ∀ w∈L,w.1=i→z.2.rate≤w.2.rate)

theorem KAxisRep_exists (L:List KAtom) (i:Bool) : ∃ r,KAxisRep L i r := by
  classical
  let S:=L.toFinset.filter (fun z=>z.1=i)
  by_cases h:S.Nonempty
  · obtain ⟨z,hz,hmin⟩:=S.exists_min_image (fun z=>z.2.rate) h
    have h' := Finset.mem_filter.mp hz
    refine ⟨(z.2.a,z.2.d),z.2.pos,z.2.le,Or.inr ⟨z,List.mem_toFinset.mp h'.1,h'.2,rfl,?_⟩⟩
    intro w hw hi
    exact hmin w (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,hi⟩)
  · refine ⟨(1,1),by decide,le_rfl,Or.inl ⟨rfl,?_⟩⟩
    intro w hw hi
    exact h ⟨w,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,hi⟩⟩

theorem KAxisRep_region (L:List KAtom) (i:Bool) (r:Nat×Nat) (hr:KAxisRep L i r)
    (u:ResourcePoint) (hu:KProper u) :
    rate r.1 r.2<axisVal i u ↔ ∃ z∈L,z.1=i ∧ u∈KProbeRegion z := by
  rcases hr.2.2 with ⟨he,hnone⟩|⟨z,hz,hzi,hr,hmin⟩
  · have hh:rate r.1 r.2=1:=by rw [←he];exact rate_self_one hr.1
    have hv:axisVal i u≤1:=by
      cases i
      · exact hu.2.2.le
      · exact hu.2.1.trans hu.2.2.le
    constructor
    · intro h
      rw [hh] at h
      exact (not_lt_of_ge hv h).elim
    · rintro ⟨z,hz,hzi,_⟩
      exact (hnone z hz hzi).elim
  · rw [hr]
    constructor
    · intro h
      exact ⟨z,hz,hzi,by simpa [KProbeRegion,hzi,axisVal,WideProbe.rate] using h⟩
    · rintro ⟨w,hw,hwi,had⟩
      have hw':w.2.rate<axisVal i u:=by simpa [KProbeRegion,hwi,axisVal] using had
      exact (hmin w hw hwi).trans_lt hw'

def KBoxAxis (p:Nat) (i:Bool) (r:Nat×Nat) : FullFormula :=
  if i then universalClose (BGrant r.1 r.2) else firstBoxGrant p r.1 r.2

theorem KAxisRep_holds (p:Nat) [Fact p.Prime] (L:List KAtom) (i:Bool) (r:Nat×Nat)
    (hr:KAxisRep L i r) (M:Model) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M)
    (hh:r.1<r.2) (h:Holds M n s (KBoxAxis p i r)) :
    ∃ z∈L,Holds M n s (KAtom.formula p z) := by
  rcases hr.2.2 with ⟨he,_⟩|⟨z,hz,hzi,hr,_⟩
  · exact ((not_lt_of_ge he.ge) hh).elim
  · refine ⟨z,hz,?_⟩
    rw [hr] at h
    cases i
    · have hp:0<p:=(Fact.out : p.Prime).pos
      have h':Holds M n s (firstBoxGrant p z.2.a z.2.d):=h
      have hw:=closedPrime_power_holds M HV p z.2.k z.2.a z.2.d hp n s h'
      simpa [KAtom.formula,hzi,WideProbe.Hsentence] using hw
    · simpa [KBoxAxis,KAtom.formula,hzi,WideProbe.Bsentence] using h

theorem KBoxFormula_holds (p:Nat) (r:BoxCode) (M:Model) (n:NEnv M) (s:SEnv M) :
    Holds M n s (KBoxFormula p r) ↔
      (r.1.1<r.1.2 ∧ Holds M n s (KBoxAxis p false r.1)) ∨
      (r.2.1<r.2.2 ∧ Holds M n s (KBoxAxis p true r.2)) := by
  by_cases h1:r.1.1<r.1.2 <;> by_cases h2:r.2.1<r.2.2 <;>
    simp [KBoxFormula,KBoxAxis,disjunction,Holds,h1,h2]

def KCommonBoxSeed (p:Nat) (A:Set ResourcePoint) : Theory :=
  fun z=>closedSeed V0.Axiom z ∨ ∃ r:BoxCode,validBox r ∧ boxAvoid A r ∧ z=KBoxFormula p r

theorem KCommonBox_entails_clause (p:Nat) [Fact p.Prime] (A:Set ResourcePoint)
    (hA:∀ u∈A,KProper u) (L:List KAtom) (hL:∀ u∈A,∃ a∈L,u∈KProbeRegion a)
    (M:Model) (hM:Satisfies M (KCommonBoxSeed p A)) (n:NEnv M) (s:SEnv M) :
    Holds M n s (disjunction (L.map (KAtom.formula p))) := by
  obtain ⟨r,hr⟩:=KAxisRep_exists L false
  obtain ⟨w,hw⟩:=KAxisRep_exists L true
  have hv:validBox (r,w):=⟨hr.1,hr.2.1,hw.1,hw.2.1⟩
  have ha:boxAvoid A (r,w):=by
    intro u hu
    obtain ⟨z,hz,hp⟩:=hL u hu
    cases hi:z.1
    · exact Or.inl ((KAxisRep_region L false r hr u (hA u hu)).mpr ⟨z,hz,hi,hp⟩)
    · exact Or.inr ((KAxisRep_region L true w hw u (hA u hu)).mpr ⟨z,hz,hi,hp⟩)
  have HV:Satisfies M V0.Axiom:=(closedSeed_models_iff_actual M _).mp (fun z hz=>hM z (Or.inl hz))
  have hbox:=hM _ (Or.inr ⟨(r,w),hv,ha,rfl⟩) n s
  have hh:=(KBoxFormula_holds p (r,w) M n s).mp hbox
  obtain ⟨z,hz,h⟩ : ∃ z∈L,Holds M n s (KAtom.formula p z) := by
    rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact KAxisRep_holds p L false r hr M HV n s h1 h2
    · exact KAxisRep_holds p L true w hw M HV n s h1 h2
  exact (disjunction_holds M n s _).mpr ⟨_,List.mem_map_of_mem hz,h⟩

theorem KCompactBox_models_iff (p:Nat) [Fact p.Prime] (A:Set ResourcePoint)
    (hP:∀ u∈A,KProper u) (M:Model) :
    Satisfies M (KCommonBoxSeed p A) ↔ Satisfies M (KCommonClauseSeed p A) := by
  constructor
  · intro h z hz n s
    rcases hz with hv|⟨L,hL,rfl⟩
    · exact h z (Or.inl hv) n s
    · exact KCommonBox_entails_clause p A hP L hL M h n s
  · intro h z hz
    rcases hz with hv|⟨r,hr,ha,rfl⟩
    · exact h z (Or.inl hv)
    · exact h _ (Or.inr ⟨KBoxProbes r hr,
        fun u hu=>(KBoxProbes_region r hr u (hP u hu)).mp (ha u hu),
        (KBoxProbes_formula p r hr).symm⟩)

theorem KCompact_common_box_presentation (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A:Set ResourcePoint) (hA:IsCompact A) (hn:A.Nonempty) (hP:∀ u∈A,KProper u) :
    syntacticClosed (KCommonBoxSeed p A)=KCompactCommon p A := by
  funext z
  apply propext
  rw [KCompact_common_clause_presentation p q hpq A hA hn hP z]
  unfold syntacticClosed
  rw [actual_theory_equivalence (fun M=>KCompactBox_models_iff p A hP M) z]

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.KBoxProbes_formula
#print axioms ATGPaperIIIActualMixedCut.KBoxProbes_region
#print axioms ATGPaperIIIActualMixedCut.KPoint_box
#print axioms ATGPaperIIIActualMixedCut.KCompact_box
#print axioms ATGPaperIIIActualMixedCut.KAxisRep_exists
#print axioms ATGPaperIIIActualMixedCut.KAxisRep_region
#print axioms ATGPaperIIIActualMixedCut.KAxisRep_holds
#print axioms ATGPaperIIIActualMixedCut.KBoxFormula_holds
#print axioms ATGPaperIIIActualMixedCut.KCommonBox_entails_clause
#print axioms ATGPaperIIIActualMixedCut.KCompactBox_models_iff
#print axioms ATGPaperIIIActualMixedCut.KCompact_common_box_presentation
