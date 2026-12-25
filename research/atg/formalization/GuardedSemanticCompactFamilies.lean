import LiteralFOLCompactness
import GuardedCompactEffective
import GuardedOrdinaryRectCover

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.LiteralFOL
open ATG.GuardedDualPrograms ATG.PaperIIICatalan Set
noncomputable section

/-- Literal semantic finite support now follows through the checked
    ordinary FOL translation and actual Mathlib compactness. Hence the
    source cut can be shrunk even for semantic entailment. -/
theorem semantic_closed_shrink (p q : Nat) {s t : ℝ} (hs : 0<s) (ht : 0<t)
    (z : FullFormula) (hz : semanticClosed (closedTwoPrime p q s t 0) z) :
    ∃ S T : ℝ,0<S ∧ 0<T ∧ S<s ∧ T<t ∧ semanticClosed (closedTwoPrime p q S T 0) z := by
  obtain ⟨W,hW,hD⟩ := literal_semantic_finite_support (closedTwoPrime p q s t 0)
    (fun w hw=>closedSeed_axioms_closed _ _ hw) z hz
  obtain ⟨S,T,hS,hT,hsS,htT,hW'⟩:=finite_support_shrink p q hs ht W hW
  refine ⟨S,T,hS,hT,hsS,htT,hz.1,?_⟩
  intro M hM n ss
  exact hD.2 M (fun w hw=>hM w (hW' w hw)) n ss

/-- Exact SEMANTIC finite positive clause spectrum including equality
    at the open cut. This uses actual compactness and the same-band
    model, not a presumed completeness theorem for custom Derives. -/
theorem semantic_mixed_clause_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t : ℝ} (hs : 0<s) (ht : 0<t) (hs1 : s≤1) (ht1 : t≤1) (L : List SideProbe) :
    semanticClosed (closedTwoPrime p q s t 0) (disjunction (L.map (sideGrant p q))) ↔
      ∃ z∈L,sideAdmitted s t z := by
  classical
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨S,T,hS,hT,hsS,htT,hD⟩:=semantic_closed_shrink p q hs ht _ h
    obtain ⟨M,hM,⟨w⟩,hP,hQ⟩:=twoPrime_joint_upper_band p q hpq
      hS.le hT.le hS.le hT.le hsS htT hs1 ht1
    have htrue := hD.2 M hM (fun _=>M.zero) (fun _=>w)
    obtain ⟨z,hz,hz'⟩:=(disjunction_holds M (fun _=>M.zero) (fun _=>w) _).mp htrue
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    rcases a with ⟨side,z⟩
    cases side
    · have hge : s≤z.rate := le_of_not_gt (hbad (false,z) ha)
      exact hP z.k z.a z.d z.pos z.den_pos z.proper hge _ _ hz'
    · have hge : t≤z.rate := le_of_not_gt (hbad (true,z) ha)
      exact hQ z.k z.a z.d z.pos z.den_pos z.proper hge _ _ hz'
  · rintro ⟨z,hz,ha⟩
    have hs' : fullScoped 0 0 (disjunction (L.map (sideGrant p q))) := by
      apply (closed_iff_shiftStable _).mpr
      apply disjunction_stable
      intro w hw
      obtain ⟨a,ha',rfl⟩:=List.mem_map.mp hw
      exact (closed_iff_shiftStable _).mp (sideGrant_closed p q a)
    exact ⟨hs',fun M hM n ss=>(disjunction_holds M n ss _).mpr
      ⟨sideGrant p q z,List.mem_map_of_mem hz,hM _ (sideGrant_ax p q s t 0 z ha) n ss⟩⟩

/-- A closed formula has environment-independent truth by the literal
    scope-locality theorem, in every two-sorted structure. -/
theorem closed_holds_env (M : Model) (p : FullFormula) (hp : fullScoped 0 0 p)
    (n n' : NEnv M) (s s' : SEnv M) : Holds M n s p↔Holds M n' s' p :=
  full_local M p hp (by intro i hi; omega) (by intro i hi; omega)

theorem mixed_model_of_admitted (p q : Nat) (u : ResourcePoint) (M : Model)
    (hV : Satisfies M (closedSeed V0.Axiom)) (n : NEnv M) (ss : SEnv M)
    (h : ∀ a : SideProbe,u∈probeRegion a→Holds M n ss (sideGrant p q a)) :
    Satisfies M (closedTwoPrime p q u.1 u.2 0) := by
  intro z hz n' ss'
  rcases closedMixed_split_ax p q u z hz with hbase|⟨a,ha,rfl⟩
  · exact hV z hbase n' ss'
  · exact (closed_holds_env M _ (sideGrant_closed p q a) n n' ss ss').mp (h a ha)

/-- One actual model of the common positive compact clauses is a model
    of SOME constituent point theory. Parameter compactness ensures
    all admitted literals at that point are true in the SAME model. -/
theorem compactClause_model_some_point (p q : Nat) (A : Set ResourcePoint) (hA : IsCompact A)
    (M : Model) (hM : Satisfies M (commonClauseSeed p q A))
    (n : NEnv M) (ss : SEnv M) :
    ∃ u∈A,Satisfies M (closedTwoPrime p q u.1 u.2 0) := by
  classical
  by_contra! h
  let Bad := {z : SideProbe // ¬Holds M n ss (sideGrant p q z)}
  let U : Bad→Set ResourcePoint := fun z=>probeRegion z.val
  have hV : Satisfies M (closedSeed V0.Axiom) := fun z hz=>hM z (Or.inl hz)
  have hcover : A⊆⋃ z,U z := by
    intro u hu
    have hbad : ∃ z : SideProbe,u∈probeRegion z ∧ ¬Holds M n ss (sideGrant p q z) := by
      by_contra! hh
      exact h u hu (mixed_model_of_admitted p q u M hV n ss hh)
    obtain ⟨z,hz,hn⟩:=hbad
    exact mem_iUnion.mpr ⟨⟨z,hn⟩,hz⟩
  obtain ⟨K,hK⟩:=hA.elim_finite_subcover U (fun z=>probeRegion_open z.val) hcover
  let L := K.toList.map Subtype.val
  have hc : ∀ u∈A,∃ a∈L,u∈probeRegion a := by
    intro u hu
    obtain ⟨z,hz,hzu⟩:=mem_iUnion₂.mp (hK hu)
    exact ⟨z.val,List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hz,rfl⟩,hzu⟩
  have hd:=hM _ (Or.inr ⟨L,hc,rfl⟩) n ss
  obtain ⟨w,hw,hholds⟩:=(disjunction_holds M n ss _).mp hd
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hw
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  exact b.property hholds

def semanticCommon (p q : Nat) (A : Set ResourcePoint) : Theory :=
  fun z=>∀ u∈A,semanticClosed (closedTwoPrime p q u.1 u.2 0) z

/-- Exact compact semantic common-clause presentation, independent of
    syntactic completeness and of uniform effective proof enumeration. -/
theorem compact_semantic_common_presentation (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty)
    (hP : ∀ u∈A,properPoint u) :
    semanticCommon p q A=semanticClosed (commonClauseSeed p q A) := by
  funext z
  apply propext
  constructor
  · intro h
    obtain ⟨u,hu⟩:=hn
    refine ⟨(h u hu).1,?_⟩
    intro M hM n ss
    obtain ⟨v,hv,hV⟩:=compactClause_model_some_point p q A hA M hM n ss
    exact (h v hv).2 M hV n ss
  · intro h u hu
    refine ⟨h.1,fun M hM n ss=>h.2 M ?_ n ss⟩
    rintro w (hw|⟨L,hL,rfl⟩) n' ss'
    · obtain ⟨w,hw,rfl⟩:=hw
      exact hM _ ⟨w,Or.inl hw,rfl⟩ n' ss'
    · exact ((semantic_mixed_clause_exact p q hpq (hP u hu).1 (hP u hu).2.1
      (hP u hu).2.2.1 (hP u hu).2.2.2 L).mpr (hL u hu)).2 M hM n' ss'

/-- Effective rational negative information yields an actual c.e. axiom
    presentation of the SEMANTIC compact common theory, with no appeal
    to any general syntactic completeness theorem. -/
theorem compact_semantic_effective_of_rect_cover (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hn : A.Nonempty)
    (hU : relativeUpper R.region A) (h : CEOpenRectCover R.region A) :
    ∃ T : Theory,GodelEnumerable T ∧ semanticClosed T=semanticCommon p q A := by
  have hP : ∀ u∈A,properPoint u := fun u hu=>(rationalRect_proper R u (hU.1 hu)).1
  refine ⟨commonBoxSeed p q A,commonBoxSeed_godelEnumerable p q A
    (cover_open_recovers_boxes R A hU (rect_cover_to_lower R A hU h)),?_⟩
  rw [compact_semantic_common_presentation p q hpq A hA hn hP]
  funext z
  apply propext
  constructor <;> rintro ⟨hsc,h⟩
  · exact ⟨hsc,fun M hm=>h M ((compactBox_models_iff p q hpq A hA hn hP M).mpr hm)⟩
  · exact ⟨hsc,fun M hm=>h M ((compactBox_models_iff p q hpq A hA hn hP M).mp hm)⟩

#print axioms semantic_closed_shrink
#print axioms semantic_mixed_clause_exact
#print axioms closed_holds_env
#print axioms mixed_model_of_admitted
#print axioms compactClause_model_some_point
#print axioms compact_semantic_common_presentation
#print axioms compact_semantic_effective_of_rect_cover
end
end ATG.GuardedResourcePrograms
