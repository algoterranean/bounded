import PaperIIIActualKClosedLattice

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms ATGPaperIII ATG.PaperIIICatalan
open Set
noncomputable section

def KProper (u : ResourcePoint) : Prop := 0<u.2 ∧ u.2≤u.1 ∧ u.1<1

def KOfPoint (u : ResourcePoint) (hu:KProper u) : KPoint :=
  ⟨u.1,u.2,hu.1,hu.2.1,hu.2.2⟩

def KProbeRegion (a:KAtom) : Set ResourcePoint :=
  {u | a.2.rate < if a.1 then u.2 else u.1}

theorem KProbeRegion_open (a:KAtom) : IsOpen (KProbeRegion a) := by
  rcases a with ⟨b,w⟩
  cases b
  · exact isOpen_lt continuous_const continuous_fst
  · exact isOpen_lt continuous_const continuous_snd

def KPointTheoryClosed (p:Nat) (u:ResourcePoint) : Theory := KClosed p u.1 u.2

def KCompactCommon (p:Nat) (A:Set ResourcePoint) : Theory :=
  fun z=>∀ u∈A,KPointTheoryClosed p u z

theorem KPointClosed_mono (p:Nat) {u v:ResourcePoint} (h:dominates u v) :
    Incl (KPointTheoryClosed p u) (KPointTheoryClosed p v) :=
  fun _ hz=>⟨hz.1,derives_mono (K_ax_mono p h.1 h.2) hz.2⟩

theorem KPointClosed_clause (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u:ResourcePoint) (hu:KProper u) (L:List KAtom) :
    KPointTheoryClosed p u (disjunction (L.map (KAtom.formula p))) ↔ ∃ a∈L,u∈KProbeRegion a :=
  KClosed_clause p q hpq (KOfPoint u hu) L

theorem KCompact_separating_clause (A:Set ResourcePoint) (hA:IsCompact A)
    (hAP:∀ u∈A,KProper u) (v:ResourcePoint) (hv:KProper v)
    (h:¬∃ u∈A,dominates u v) :
    ∃ L:List KAtom,(∀ u∈A,∃ a∈L,u∈KProbeRegion a) ∧ (∀ a∈L,v∉KProbeRegion a) := by
  classical
  let Bad := {a:KAtom // v∉KProbeRegion a}
  let U : Bad→Set ResourcePoint := fun a=>KProbeRegion a.val
  have hcover : A⊆⋃ a,U a := by
    intro u hu
    have hnot : ¬(KOfPoint u (hAP u hu)).le (KOfPoint v hv) :=
      fun hh=>h ⟨u,hu,hh⟩
    obtain ⟨a,ha,hvnot⟩:=KPoint.separates (KOfPoint u (hAP u hu)) (KOfPoint v hv) hnot
    exact mem_iUnion.mpr ⟨⟨a,hvnot⟩,ha⟩
  obtain ⟨K,hK⟩:=hA.elim_finite_subcover U (fun a=>KProbeRegion_open a.val) hcover
  refine ⟨K.toList.map Subtype.val,?_,?_⟩
  · intro u hu
    obtain ⟨a,ha,hh⟩:=mem_iUnion₂.mp (hK hu)
    exact ⟨a.val,List.mem_map.mpr ⟨a,Finset.mem_toList.mpr ha,rfl⟩,hh⟩
  · intro a ha
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp ha
    exact w.property

theorem KCompact_order (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A B:Set ResourcePoint) (hA:IsCompact A)
    (hAP:∀ u∈A,KProper u) (hBP:∀ u∈B,KProper u) :
    Incl (KCompactCommon p A) (KCompactCommon p B) ↔ ∀ v∈B,∃ u∈A,dominates u v := by
  constructor
  · intro H v hv
    by_contra h
    obtain ⟨L,hL,hvL⟩:=KCompact_separating_clause A hA hAP v (hBP v hv) h
    let z:=disjunction (L.map (KAtom.formula p))
    have hz:KCompactCommon p A z:=fun u hu=>(KPointClosed_clause p q hpq u (hAP u hu) L).mpr (hL u hu)
    obtain ⟨a,ha,hgood⟩:=(KPointClosed_clause p q hpq v (hBP v hv) L).mp (H hz v hv)
    exact hvL a ha hgood
  · intro H z hz v hv
    obtain ⟨u,hu,huv⟩:=H v hv
    exact KPointClosed_mono p huv (hz u hu)

theorem KCompact_upward_order (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A B:Set ResourcePoint) (hA:IsCompact A)
    (hAP:∀ u∈A,KProper u) (hBP:∀ u∈B,KProper u) :
    Incl (KCompactCommon p A) (KCompactCommon p B) ↔ upward B⊆upward A :=
  (KCompact_order p q hpq A B hA hAP hBP).trans (upward_order_iff A B)

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.KProbeRegion_open
#print axioms ATGPaperIIIActualMixedCut.KPointClosed_mono
#print axioms ATGPaperIIIActualMixedCut.KPointClosed_clause
#print axioms ATGPaperIIIActualMixedCut.KCompact_separating_clause
#print axioms ATGPaperIIIActualMixedCut.KCompact_order
#print axioms ATGPaperIIIActualMixedCut.KCompact_upward_order
