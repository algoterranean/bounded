import GuardedCompactClauses

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIII
open ATG.GuardedDualPrograms ATG.PaperIIICatalan
open Set
noncomputable section

def pointJoin (u v : ResourcePoint) : ResourcePoint := (max u.1 v.1,max u.2 v.2)
def joinFamily (A B : Set ResourcePoint) : Set ResourcePoint :=
  (fun uv : ResourcePoint×ResourcePoint=>pointJoin uv.1 uv.2) '' (A×ˢB)

theorem pointJoin_left (u v : ResourcePoint) : dominates u (pointJoin u v) :=
  ⟨le_max_left ..,le_max_left ..⟩
theorem pointJoin_right (u v : ResourcePoint) : dominates v (pointJoin u v) :=
  ⟨le_max_right ..,le_max_right ..⟩

theorem pointJoin_proper {u v : ResourcePoint} (hu : properPoint u) (hv : properPoint v) :
    properPoint (pointJoin u v) :=
  ⟨hu.1.trans_le (le_max_left ..),hu.2.1.trans_le (le_max_left ..),
    max_le hu.2.2.1 hv.2.2.1,max_le hu.2.2.2 hv.2.2.2⟩

theorem joinFamily_compact {A B : Set ResourcePoint} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (joinFamily A B) := by
  apply (hA.prod hB).image
  exact ((continuous_fst.comp continuous_fst).max (continuous_fst.comp continuous_snd)).prodMk
    ((continuous_snd.comp continuous_fst).max (continuous_snd.comp continuous_snd))

theorem mixedPoint_join (p q : Nat) (u v : ResourcePoint) :
    StableJoin (mixedPointTheory p q u) (mixedPointTheory p q v)=
      mixedPointTheory p q (pointJoin u v) :=
  closedMixed_point_join p q u.1 u.2 v.1 v.2 0

theorem probe_join_iff (z : SideProbe) (u v : ResourcePoint) :
    pointJoin u v∈probeRegion z ↔ u∈probeRegion z ∨ v∈probeRegion z := by
  rcases z with ⟨i,z⟩
  cases i
  · change z.rate < max u.1 v.1 ↔ z.rate<u.1 ∨ z.rate<v.1
    exact lt_max_iff
  · change z.rate < max u.2 v.2 ↔ z.rate<u.2 ∨ z.rate<v.2
    exact lt_max_iff

theorem compactCommon_closed (p q : Nat) (A : Set ResourcePoint) (hA : A.Nonempty) :
    ClosedDeductive (compactCommon p q A) := by
  refine ⟨fun z hz=>?_,?_⟩
  · obtain ⟨u,hu⟩:=hA
    exact (closed_iff_shiftStable _).mp (hz u hu).1
  · intro z hs hd u hu
    exact ⟨(closed_iff_shiftStable z).mpr hs,derives_replace (fun x hx=>(hx u hu).2) hd⟩

theorem compactCommon_union (p q : Nat) (A B : Set ResourcePoint) :
    compactCommon p q (A∪B)=dedMeet (compactCommon p q A) (compactCommon p q B) := by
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
theorem compactCommon_join (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A B : Set ResourcePoint) (hA : IsCompact A) (hB : IsCompact B)
    (hnA : A.Nonempty) (hnB : B.Nonempty)
    (hAP : ∀ u∈A,properPoint u) (hBP : ∀ u∈B,properPoint u) :
    StableJoin (compactCommon p q A) (compactCommon p q B)=compactCommon p q (joinFamily A B) := by
  classical
  funext z
  apply propext
  constructor
  · rintro ⟨hs,hd⟩ w ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    rw [←mixedPoint_join]
    exact ⟨hs,derives_mono (fun x hx=>hx.imp (fun h=>h u hu) (fun h=>h v hv)) hd⟩
  · intro H
    have hJ : IsCompact (joinFamily A B) := joinFamily_compact hA hB
    have hnJ : (joinFamily A B).Nonempty := by
      obtain ⟨u,hu⟩:=hnA
      obtain ⟨v,hv⟩:=hnB
      exact ⟨pointJoin u v,⟨(u,v),⟨hu,hv⟩,rfl⟩⟩
    have hJP : ∀ u∈joinFamily A B,properPoint u := by
      rintro w ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      exact pointJoin_proper (hAP u hu) (hBP v hv)
    obtain ⟨hs,hd⟩:=(compact_common_clause_presentation p q hpq _ hJ hnJ hJP z).mp H
    refine ⟨(closed_iff_shiftStable _).mp hs,derives_replace ?_ hd⟩
    rintro w (hw|⟨L,hL,rfl⟩)
    · obtain ⟨v,hv,rfl⟩:=hw
      exact .axiomOf (Or.inl (fun u hu=>⟨universalClose_closed _,.axiomOf ⟨v,Or.inl hv,rfl⟩⟩))
    · by_cases h : ∀ u∈A,∃ a∈L,u∈probeRegion a
      · exact .axiomOf (Or.inl (fun u hu=>(mixedPoint_clause p q hpq u (hAP u hu) L).mpr (h u hu)))
      · push_neg at h
        obtain ⟨u,hu,hbad⟩:=h
        apply Derives.axiomOf
        right
        intro v hv
        apply (mixedPoint_clause p q hpq v (hBP v hv) L).mpr
        obtain ⟨a,ha,hh⟩:=hL (pointJoin u v) ⟨(u,v),⟨hu,hv⟩,rfl⟩
        exact ⟨a,ha,((probe_join_iff a u v).mp hh).resolve_left (hbad a ha)⟩

def clauseRegion (L : List SideProbe) : Set ResourcePoint :=
  {u | ∃ a∈L,u∈probeRegion a}

theorem clauseRegion_open (L : List SideProbe) : IsOpen (clauseRegion L) := by
  induction L with
  | nil=>
    have he : clauseRegion []=∅ := by ext u; simp [clauseRegion]
    rw [he]; exact isOpen_empty
  | cons a L ih=>
    have he : clauseRegion (a::L)=probeRegion a∪clauseRegion L := by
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
    exact (probeRegion_open a).union ih

theorem clauseRegion_join (L : List SideProbe) (u v : ResourcePoint) :
    pointJoin u v∈clauseRegion L ↔ u∈clauseRegion L ∨ v∈clauseRegion L := by
  constructor
  · rintro ⟨a,ha,h⟩
    rcases (probe_join_iff a u v).mp h with h|h
    · exact Or.inl ⟨a,ha,h⟩
    · exact Or.inr ⟨a,ha,h⟩
  · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩)
    · exact ⟨a,ha,(probe_join_iff a u v).mpr (Or.inl h)⟩
    · exact ⟨a,ha,(probe_join_iff a u v).mpr (Or.inr h)⟩

def relativeUpper (Q A : Set ResourcePoint) : Prop :=
  A⊆Q ∧ ∀ u∈A,∀ v∈Q,dominates u v→v∈A

/-- Key compactness step: if a clause covers an intersection of compact
    relative upper sets, it covers SOME member. A finite list of failures
    combines by actual max into one joint failure; no assumption about
    independence of valuations is required. -/
theorem compact_upper_clause_disj {I : Type} [Nonempty I] (Q : Set ResourcePoint)
    (hQ : IsCompact Q) (hmax : ∀ u∈Q,∀ v∈Q,pointJoin u v∈Q)
    (A : I→Set ResourcePoint) (hA : ∀ i,IsCompact (A i))
    (hU : ∀ i,relativeUpper Q (A i)) (L : List SideProbe)
    (h : (⋂ i,A i)⊆clauseRegion L) : ∃ i,A i⊆clauseRegion L := by
  classical
  by_contra! H
  let F := Q∩(clauseRegion L)ᶜ
  have hF : IsCompact F := hQ.inter_right (clauseRegion_open L).isClosed_compl
  have hnone : (F∩⋂ i,A i)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨⟨hu,hbad⟩,hgood⟩
    exact hbad (h hgood)
  obtain ⟨K,hK⟩:=hF.elim_finite_subfamily_closed A (fun i=>(hA i).isClosed) hnone
  have Hbad : ∀ i,∃ u∈A i,u∉clauseRegion L := by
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
      have hwf : pointJoin u v∉clauseRegion L := by
        intro hh
        exact ((clauseRegion_join L u v).mp hh).elim hu.2 hvf
      refine ⟨pointJoin u v,⟨hwQ,hwf⟩,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hU j).2 v hv _ hwQ (pointJoin_right ..)
      · exact (hU j).2 u (huK j hj) _ hwQ (pointJoin_left ..)
  obtain ⟨u,hu,hui⟩:=hfin K
  have hmem : u∈F∩⋂ i∈K,A i := ⟨hu,Set.mem_iInter.mpr (fun i=>Set.mem_iInter.mpr (hui i))⟩
  rw [hK] at hmem
  exact hmem

def actualFamilyJoin {I : Type} (p q : Nat) (A : I→Set ResourcePoint) : Theory :=
  fun z=>fullScoped 0 0 z ∧ Provable (fun w=>∃ i,compactCommon p q (A i) w) z

/-- Arbitrary nonempty join of actual compact upper-set theories is the
    common theory of their intersection, in the full literal closed
    deductive lattice. No infinitary inference rule is introduced. -/
theorem compact_upper_arbitrary_join {I : Type} [Nonempty I]
    (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (Q : Set ResourcePoint) (hQ : IsCompact Q) (hQP : ∀ u∈Q,properPoint u)
    (hmax : ∀ u∈Q,∀ v∈Q,pointJoin u v∈Q)
    (top : ResourcePoint) (htop : top∈Q) (htopmax : ∀ u∈Q,dominates u top)
    (A : I→Set ResourcePoint) (hA : ∀ i,IsCompact (A i))
    (hU : ∀ i,relativeUpper Q (A i)) (hn : ∀ i,(A i).Nonempty) :
    actualFamilyJoin p q A=compactCommon p q (⋂ i,A i) := by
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
    obtain ⟨hs,hd⟩:=(compact_common_clause_presentation p q hpq J hjc hjn
      (fun u hu=>hQP u (hjQ hu)) z).mp hz
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro w (hw|⟨L,hL,rfl⟩)
    · obtain ⟨i⟩ := (inferInstance : Nonempty I)
      obtain ⟨v,hv,rfl⟩:=hw
      exact .axiomOf ⟨i,fun u hu=>⟨universalClose_closed _,.axiomOf ⟨v,Or.inl hv,rfl⟩⟩⟩
    · obtain ⟨i,hi⟩:=compact_upper_clause_disj Q hQ hmax A hA hU L hL
      exact .axiomOf ⟨i,fun u hu=>(mixedPoint_clause p q hpq u (hQP u ((hU i).1 hu)) L).mpr (hi hu)⟩

#print axioms pointJoin_left
#print axioms pointJoin_right
#print axioms pointJoin_proper
#print axioms joinFamily_compact
#print axioms mixedPoint_join
#print axioms probe_join_iff
#print axioms compactCommon_closed
#print axioms compactCommon_union
#print axioms compactCommon_join
#print axioms clauseRegion_open
#print axioms clauseRegion_join
#print axioms compact_upper_clause_disj
#print axioms compact_upper_arbitrary_join
end
end ATG.GuardedResourcePrograms
