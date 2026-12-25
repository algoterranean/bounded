import PaperIIIActualKCompactPresentation
import GuardedCompactJoins

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms ATGPaperIII
open ATG.GuardedDualPrograms ATG.PaperIIICatalan
open Set
noncomputable section

theorem KPointJoin_proper {u v:ResourcePoint} (hu:KProper u) (hv:KProper v) :
    KProper (pointJoin u v) :=
  ⟨hu.1.trans_le (le_max_left ..),max_le_max hu.2.1 hv.2.1,max_lt hu.2.2 hv.2.2⟩

theorem KPoint_join (p:Nat) (u v:ResourcePoint) (hu:KProper u) (hv:KProper v) :
    StableJoin (KPointTheoryClosed p u) (KPointTheoryClosed p v)=
      KPointTheoryClosed p (pointJoin u v) :=
  KClosed_join_actual p (KOfPoint u hu) (KOfPoint v hv)

theorem KProbe_join_iff (z : KAtom) (u v : ResourcePoint) :
    pointJoin u v∈KProbeRegion z ↔ u∈KProbeRegion z ∨ v∈KProbeRegion z := by
  rcases z with ⟨i,z⟩
  cases i
  · change z.rate < max u.1 v.1 ↔ z.rate<u.1 ∨ z.rate<v.1
    exact lt_max_iff
  · change z.rate < max u.2 v.2 ↔ z.rate<u.2 ∨ z.rate<v.2
    exact lt_max_iff

theorem KCompactCommon_closed (p : Nat) (A : Set ResourcePoint) (hA : A.Nonempty) :
    ClosedDeductive (KCompactCommon p A) := by
  refine ⟨fun z hz=>?_,?_⟩
  · obtain ⟨u,hu⟩:=hA
    exact (closed_iff_shiftStable _).mp (hz u hu).1
  · intro z hs hd u hu
    exact ⟨(closed_iff_shiftStable z).mpr hs,derives_replace (fun x hx=>(hx u hu).2) hd⟩

theorem KCompactCommon_union (p : Nat) (A B : Set ResourcePoint) :
    KCompactCommon p (A∪B)=dedMeet (KCompactCommon p A) (KCompactCommon p B) := by
  funext z
  apply propext
  constructor
  · intro h
    exact ⟨fun u hu=>h u (Or.inl hu),fun u hu=>h u (Or.inr hu)⟩
  · rintro ⟨hA,hB⟩ u (hu|hu)
    · exact hA u hu
    · exact hB u hu

/-- Actual finite join of compact families is the common theory of
    coordinatewise maxima, with no abstract distributivity assumption. -/
theorem KCompactCommon_join (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A B : Set ResourcePoint) (hA : IsCompact A) (hB : IsCompact B)
    (hnA : A.Nonempty) (hnB : B.Nonempty)
    (hAP : ∀ u∈A,KProper u) (hBP : ∀ u∈B,KProper u) :
    StableJoin (KCompactCommon p A) (KCompactCommon p B)=KCompactCommon p (joinFamily A B) := by
  classical
  funext z
  apply propext
  constructor
  · rintro ⟨hs,hd⟩ w ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    rw [←KPoint_join p u v (hAP u hu) (hBP v hv)]
    exact ⟨hs,derives_mono (fun x hx=>hx.imp (fun h=>h u hu) (fun h=>h v hv)) hd⟩
  · intro H
    have hJ : IsCompact (joinFamily A B) := joinFamily_compact hA hB
    have hnJ : (joinFamily A B).Nonempty := by
      obtain ⟨u,hu⟩:=hnA
      obtain ⟨v,hv⟩:=hnB
      exact ⟨pointJoin u v,⟨(u,v),⟨hu,hv⟩,rfl⟩⟩
    have hJP : ∀ u∈joinFamily A B,KProper u := by
      rintro w ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      exact KPointJoin_proper (hAP u hu) (hBP v hv)
    obtain ⟨hs,hd⟩:=(KCompact_common_clause_presentation p q hpq _ hJ hnJ hJP z).mp H
    refine ⟨(closed_iff_shiftStable _).mp hs,derives_replace ?_ hd⟩
    rintro w (hw|⟨L,hL,rfl⟩)
    · obtain ⟨v,hv,rfl⟩:=hw
      exact .axiomOf (Or.inl (fun u hu=>⟨universalClose_closed _,universalClose_provable _ (.axiomOf (Or.inl hv))⟩))
    · by_cases h : ∀ u∈A,∃ a∈L,u∈KProbeRegion a
      · exact .axiomOf (Or.inl (fun u hu=>(KPointClosed_clause p q hpq u (hAP u hu) L).mpr (h u hu)))
      · push_neg at h
        obtain ⟨u,hu,hbad⟩:=h
        apply Derives.axiomOf
        right
        intro v hv
        apply (KPointClosed_clause p q hpq v (hBP v hv) L).mpr
        obtain ⟨a,ha,hh⟩:=hL (pointJoin u v) ⟨(u,v),⟨hu,hv⟩,rfl⟩
        exact ⟨a,ha,((KProbe_join_iff a u v).mp hh).resolve_left (hbad a ha)⟩

def KClauseRegion (L : List KAtom) : Set ResourcePoint :=
  {u | ∃ a∈L,u∈KProbeRegion a}

theorem KClauseRegion_open (L : List KAtom) : IsOpen (KClauseRegion L) := by
  induction L with
  | nil=>
    have he : KClauseRegion []=∅ := by ext u; simp [KClauseRegion]
    rw [he]; exact isOpen_empty
  | cons a L ih=>
    have he : KClauseRegion (a::L)=KProbeRegion a∪KClauseRegion L := by
      ext u
      constructor
      · rintro ⟨b,hb,h⟩
        rcases List.mem_cons.mp hb with rfl|hb
        · exact Or.inl h
        · exact Or.inr ⟨b,hb,h⟩
      · rintro (h|⟨b,hb,h⟩)
        · exact ⟨a,by simp,h⟩
        · exact ⟨b,List.mem_cons_of_mem _ hb,h⟩
    rw [he]
    exact (KProbeRegion_open a).union ih

theorem KClauseRegion_join (L : List KAtom) (u v : ResourcePoint) :
    pointJoin u v∈KClauseRegion L ↔ u∈KClauseRegion L ∨ v∈KClauseRegion L := by
  constructor
  · rintro ⟨a,ha,h⟩
    rcases (KProbe_join_iff a u v).mp h with h|h
    · exact Or.inl ⟨a,ha,h⟩
    · exact Or.inr ⟨a,ha,h⟩
  · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩)
    · exact ⟨a,ha,(KProbe_join_iff a u v).mpr (Or.inl h)⟩
    · exact ⟨a,ha,(KProbe_join_iff a u v).mpr (Or.inr h)⟩


/-- Key compactness step: if a clause covers an intersection of compact
    relative upper sets, it covers SOME member. A finite list of failures
    combines by actual max into one joint failure; no assumption about
    independence of valuations is required. -/
theorem KCompact_upper_clause_disj {I : Type} [Nonempty I] (Q : Set ResourcePoint)
    (hQ : IsCompact Q) (hmax : ∀ u∈Q,∀ v∈Q,pointJoin u v∈Q)
    (A : I→Set ResourcePoint) (hA : ∀ i,IsCompact (A i))
    (hU : ∀ i,relativeUpper Q (A i)) (L : List KAtom)
    (h : (⋂ i,A i)⊆KClauseRegion L) : ∃ i,A i⊆KClauseRegion L := by
  classical
  by_contra! H
  let F := Q∩(KClauseRegion L)ᶜ
  have hF : IsCompact F := hQ.inter_right (KClauseRegion_open L).isClosed_compl
  have hnone : (F∩⋂ i,A i)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨⟨hu,hbad⟩,hgood⟩
    exact hbad (h hgood)
  obtain ⟨K,hK⟩:=hF.elim_finite_subfamily_closed A (fun i=>(hA i).isClosed) hnone
  have Hbad : ∀ i,∃ u∈A i,u∉KClauseRegion L := by
    intro i
    exact Set.not_subset.mp (H i)
  have hfin : ∀ K : Finset I,∃ u∈F,∀ i∈K,u∈A i := by
    intro K
    induction K using Finset.induction_on with
    | empty=>
      obtain ⟨i⟩ := (inferInstance : Nonempty I)
      obtain ⟨u,hu,hf⟩:=Hbad i
      exact ⟨u,⟨(hU i).1 hu,hf⟩,by simp⟩
    | @insert i K hi ih=>
      obtain ⟨u,hu,huK⟩:=ih
      obtain ⟨v,hv,hvf⟩:=Hbad i
      have hvQ := (hU i).1 hv
      have hwQ := hmax u hu.1 v hvQ
      have hwf : pointJoin u v∉KClauseRegion L := by
        intro hh
        exact ((KClauseRegion_join L u v).mp hh).elim hu.2 hvf
      refine ⟨pointJoin u v,⟨hwQ,hwf⟩,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hU j).2 v hv _ hwQ (pointJoin_right ..)
      · exact (hU j).2 u (huK j hj) _ hwQ (pointJoin_left ..)
  obtain ⟨u,hu,hui⟩:=hfin K
  have hmem : u∈F∩⋂ i∈K,A i := ⟨hu,Set.mem_iInter.mpr (fun i=>Set.mem_iInter.mpr (hui i))⟩
  rw [hK] at hmem
  exact hmem

def KActualFamilyJoin {I : Type} (p : Nat) (A : I→Set ResourcePoint) : Theory :=
  fun z=>fullScoped 0 0 z ∧ Provable (fun w=>∃ i,KCompactCommon p (A i) w) z

/-- Arbitrary nonempty join of actual compact upper-set theories is the
    common theory of their intersection, in the full literal closed
    deductive lattice. No infinitary inference rule is introduced. -/
theorem KCompact_upper_arbitrary_join {I : Type} [Nonempty I]
    (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (Q : Set ResourcePoint) (hQ : IsCompact Q) (hQP : ∀ u∈Q,KProper u)
    (hmax : ∀ u∈Q,∀ v∈Q,pointJoin u v∈Q)
    (top : ResourcePoint) (htop : top∈Q) (htopmax : ∀ u∈Q,dominates u top)
    (A : I→Set ResourcePoint) (hA : ∀ i,IsCompact (A i))
    (hU : ∀ i,relativeUpper Q (A i)) (hn : ∀ i,(A i).Nonempty) :
    KActualFamilyJoin p A=KCompactCommon p (⋂ i,A i) := by
  classical
  let J := ⋂ i,A i
  have hjQ : J⊆Q := by
    intro u hu
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact (hU i).1 (Set.mem_iInter.mp hu i)
  have hjc : IsCompact J := hQ.of_isClosed_subset (isClosed_iInter (fun i=>(hA i).isClosed)) hjQ
  have hjn : J.Nonempty := by
    refine ⟨top,Set.mem_iInter.mpr ?_⟩
    intro i
    obtain ⟨u,hu⟩:=hn i
    exact (hU i).2 u hu top htop (htopmax u ((hU i).1 hu))
  funext z
  apply propext
  constructor
  · rintro ⟨hs,hd⟩ u hu
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro w ⟨i,hw⟩
    exact (hw u (Set.mem_iInter.mp hu i)).2
  · intro hz
    obtain ⟨hs,hd⟩:=(KCompact_common_clause_presentation p q hpq J hjc hjn
      (fun u hu=>hQP u (hjQ hu)) z).mp hz
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro w (hw|⟨L,hL,rfl⟩)
    · obtain ⟨i⟩ := (inferInstance : Nonempty I)
      obtain ⟨v,hv,rfl⟩:=hw
      exact .axiomOf ⟨i,fun u hu=>⟨universalClose_closed _,universalClose_provable _ (.axiomOf (Or.inl hv))⟩⟩
    · obtain ⟨i,hi⟩:=KCompact_upper_clause_disj Q hQ hmax A hA hU L hL
      exact .axiomOf ⟨i,fun u hu=>(KPointClosed_clause p q hpq u (hQP u ((hU i).1 hu)) L).mpr (hi hu)⟩


end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.KPointJoin_proper
#print axioms ATGPaperIIIActualMixedCut.KPoint_join
#print axioms ATGPaperIIIActualMixedCut.KProbe_join_iff
#print axioms ATGPaperIIIActualMixedCut.KCompactCommon_closed
#print axioms ATGPaperIIIActualMixedCut.KCompactCommon_union
#print axioms ATGPaperIIIActualMixedCut.KCompactCommon_join
#print axioms ATGPaperIIIActualMixedCut.KClauseRegion_open
#print axioms ATGPaperIIIActualMixedCut.KClauseRegion_join
#print axioms ATGPaperIIIActualMixedCut.KCompact_upper_clause_disj
#print axioms ATGPaperIIIActualMixedCut.KCompact_upper_arbitrary_join
