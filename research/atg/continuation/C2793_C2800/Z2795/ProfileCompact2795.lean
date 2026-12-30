import Simulation2787

namespace Z2795
open Set Filter
variable {I S : Type} (profile : I → S → Prop) (target : S → Prop)

-- I indexes candidate pointed models. A profile is the actual truth
-- predicate of one certificate-existence statement at its marked input.
def FiniteRealizes : Prop :=
  ∀ T : Finset S, ∃ i : I, ∀ s ∈ T, profile i s ↔ target s

def profileConstraint (s:S) : Set I := {i|profile i s ↔ target s}

theorem finite_support (T : Finset (Set I))
    (hT : (T : Set (Set I)) ⊆ Set.range (profileConstraint profile target)) :
    ∃ C : Finset S, ∀ i, (∀ s ∈ C, profile i s ↔ target s) → ∀ t ∈ T, i ∈ t := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert t T ht ih =>
    obtain ⟨C,hC⟩ := ih (fun z hz=>hT (Finset.mem_insert_of_mem hz))
    obtain ⟨s,rfl⟩ := hT (Finset.mem_insert_self t T)
    refine ⟨insert s C,?_⟩
    intro i hi z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hi s (Finset.mem_insert_self _ _)
    · exact hC i (fun x hx=>hi x (Finset.mem_insert_of_mem hx)) z hz

theorem profile_ultrafilter (h : FiniteRealizes profile target) :
    ∃ U : Ultrafilter I, ∀ s, {i|profile i s} ∈ U ↔ target s := by
  classical
  have hfip : ∀ T : Finset (Set I),
      (T : Set (Set I)) ⊆ Set.range (profileConstraint profile target) →
      (⋂₀ (T : Set (Set I))).Nonempty := by
    intro T hT
    obtain ⟨C,hC⟩:=finite_support profile target T hT
    obtain ⟨i,hi⟩:=h C
    exact ⟨i,Set.mem_sInter.mpr (hC i hi)⟩
  obtain ⟨U,hU⟩:=Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ hfip
  refine ⟨U,?_⟩
  intro s
  have hc : profileConstraint profile target s ∈ U:=hU ⟨s,rfl⟩
  constructor
  · intro hp
    by_contra hn
    have hneg : ({i|profile i s}:Set I)ᶜ∈U:=
      mem_of_superset hc (fun i hi hpi=>hn (hi.mp hpi))
    exact (Ultrafilter.compl_mem_iff_notMem.mp hneg) hp
  · intro ht
    exact mem_of_superset hc (fun i hi=>hi.mpr ht)

-- Finite mixed domains are a meet of all positives and a join of
-- all negatives. The exact countermodel is nonexistence of a translator.
variable {X W : Type} {m n : Nat}
variable (P : Fin m → X → W → Prop) (Q : Fin n → X → W → Prop)

def MeetProof (x:X) (p:Fin m→W) : Prop := ∀ i,P i x (p i)
def JoinProof (x:X) (q:Fin n×W) : Prop := Q q.1 x q.2

theorem meet_domain (x:X) : (∃ p,MeetProof P x p) ↔ ∀ i,∃ z,P i x z := by
  constructor
  · rintro ⟨p,hp⟩ i
    exact ⟨p i,hp i⟩
  · intro h
    classical
    exact ⟨fun i=>Classical.choose (h i),fun i=>Classical.choose_spec (h i)⟩

theorem join_domain (x:X) : (∃ q,JoinProof Q x q) ↔ ∃ j z,Q j x z := by
  constructor
  · rintro ⟨⟨j,z⟩,h⟩
    exact ⟨j,z,h⟩
  · rintro ⟨j,z,h⟩
    exact ⟨(j,z),h⟩

variable {G : Type}
variable (run : G → X × (Fin m → W) → Fin n × W)

def A (i:X×(Fin m→W)) : Prop := MeetProof P i.1 i.2
def B (g:G) (i:X×(Fin m→W)) : Prop := JoinProof Q i.1 (run g i)

theorem finite_pattern_exact (combine:Z2787.Combine (B Q run)) :
    (¬ Z2787.Translator (A P) (B Q run)) ↔
    ∃ U : Ultrafilter (X×(Fin m→W)),
      {i|A P i}∈U ∧ ¬ ∃ g,{i|B Q run g i}∈U := by
  classical
  rw [Z2787.translator_iff_ultrahulls _ _ combine]
  simp [Z2787.AllUltrahulls]

-- Chain profiles: finite cut realizability needs only a single mixed
-- witness for the extremal positive/negative pair. The candidate class
-- includes full and empty profiles for the one-sided finite patterns.
variable {K : Type} {D : Type} [LinearOrder D]
variable (chainProfile:K→D→Prop)

theorem chain_cut_finite (cut : D→Prop)
    (upper : ∀ a b,a≤b→cut a→cut b)
    (monotoneProfile : ∀ i a b,a≤b→chainProfile i a→chainProfile i b)
    (full : ∃i,∀ d,chainProfile i d)
    (empty : ∃i,∀ d,¬chainProfile i d)
    (separate : ∀ a b,a<b→∃i,chainProfile i b∧¬chainProfile i a) :
    FiniteRealizes chainProfile cut := by
  classical
  intro T
  let pos := T.filter cut
  let neg := T.filter (fun d=>¬cut d)
  by_cases hp:pos.Nonempty
  · by_cases hn:neg.Nonempty
    · let b:=pos.min' hp
      let a:=neg.max' hn
      have hbT:b∈pos:=Finset.min'_mem _ _
      have haT:a∈neg:=Finset.max'_mem _ _
      have hb:cut b:=(Finset.mem_filter.mp hbT).2
      have ha:¬cut a:=(Finset.mem_filter.mp haT).2
      have hab:a<b:=lt_of_not_ge (fun h=>ha (upper b a h hb))
      obtain ⟨i,hib,hia⟩:=separate a b hab
      refine ⟨i,?_⟩
      intro d hd
      constructor
      · intro hi
        by_contra hnd
        have hdneg:d∈neg:=Finset.mem_filter.mpr ⟨hd,hnd⟩
        exact hia (monotoneProfile i d a (Finset.le_max' _ _ hdneg) hi)
      · intro hcd
        have hdpos:d∈pos:=Finset.mem_filter.mpr ⟨hd,hcd⟩
        exact monotoneProfile i b d (Finset.min'_le _ _ hdpos) hib
    · obtain ⟨i,hi⟩:=full
      refine ⟨i,fun d hd=>⟨fun _=>?_,fun _=>hi d⟩⟩
      by_contra hnd
      exact hn ⟨d,Finset.mem_filter.mpr ⟨hd,hnd⟩⟩
  · obtain ⟨i,hi⟩:=empty
    refine ⟨i,fun d hd=>⟨fun h=>False.elim (hi d h),fun h=>False.elim (hp ⟨d,Finset.mem_filter.mpr ⟨hd,h⟩⟩)⟩⟩

#print axioms finite_support
#print axioms profile_ultrafilter
#print axioms meet_domain
#print axioms join_domain
#print axioms finite_pattern_exact
#print axioms chain_cut_finite
end Z2795
