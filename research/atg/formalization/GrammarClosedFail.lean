import GrammarClosed

namespace ATG.GrammarClosed
open ATG.TwoSorted FullFormula ATG.GrammarBundle ATG.GrammarBundleCut
open ATG.MonotoneTV0 ATG.StandardV0 ATG.NonstandardArithmetic
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.GrammarRecords
open ATG.GrammarCYK ATG.GrammarRuleProjection ATG.GrammarArbitraryCYK
open Filter
noncomputable section

theorem std_fail_true : FailProp stdCanonical := by
  intro q w m e z D G W T B hv
  let empty : stdCanonical.Str := ⟨[],Or.inl rfl⟩
  have hg := (grammar_invariant stdCanonical q w m e z stdCanonical.zero D G W T B empty empty).mpr hv
  have hg' := (std_eval grammar q w m e z stdCanonical.zero D G W T B empty empty).mp hg
  obtain ⟨rs,hd,hR⟩ := grammar_decode hg'
  obtain ⟨a,F,C,ha,hF,hC,hl,hm,hcheck,hbad⟩ :=
    ATG.GrammarLowerStandard.decoded_CYK_error G.val q (decide ((show Nat from e)=1)) rs hd
  let F' : stdCanonical.Str := ⟨F,hF⟩
  let C' : stdCanonical.Str := ⟨C,hC⟩
  have hcyk := (cyk_standard q w m e z a D.val G.val W.val T.val B.val C F rs
    (by omega) hR).mpr hcheck
  refine ⟨a,F',C',⟨hl,hm⟩,(std_eval cyk q w m e z a D G W T B C' F').mpr hcyk,?_⟩
  intro hag
  have h := (std_eval agrees q w m e z a D G W T B C' F').mp hag
  have hroot : Eval stdModel (nEnv q w m e z a) (sEnv D.val G.val W.val T.val B.val C F) root ↔
    bitAt C 0 0 a := by
    rw [root_standard]
    have hnez : a≠0 := by omega
    simp [ha,hnez]
  have htarget := target_standard q w m e z a D.val G.val W.val T.val B.val C F
  exact hbad (hroot.symm.trans ((show _ ↔ _ from ⟨h.1,h.2⟩).trans htarget))

/-- General bounded formula transfer at the fixed actual grammar bundle,
with an arbitrary supplied CYK array C. Unlike cut_bundle_total, no
assumption on C's correctness is made. -/
theorem cut_eval_coordinates (p : Formula) (a : canonicalCut.Num) (C F : canonicalCut.Str)
    (f : Nat→Nat) (c g : Nat→List Bool)
    (hf : ofSeq f=a.val) (hc : ofStrings c=C.val) (hg : ofStrings g=F.val) :
    Eval canonicalCut (cutN a) (cutS C F) p ↔
      ∀ᶠ i in (U : Filter Nat), Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) (f i))
        (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) (c i) (g i)) p := by
  rw [canonical_absoluteness]
  let nr : NR := fun j=>if j=0 then Q else if j=1 then Wd else if j=2 then Rn else
    if j=3 then (fun _=>0) else if j=4 then Z else f
  let sr : SR := fun j=>if j=0 then DD else if j=1 then GG else if j=2 then WW else
    if j=3 then TT else if j=4 then BB else if j=5 then c else g
  have hn : canonicalInclusion.nImage (cutN a)=Nrep nr := by
    funext j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
      by_cases h3 : j=3 <;> by_cases h4 : j=4 <;>
      simp [cutN,nr,InitialEmbedding.nImage,canonicalInclusion,Nrep,qCut,wCut,mCut,eCut,zCut,h0,h1,h2,h3,h4,hf,standard]
  have hs : canonicalInclusion.sImage (cutS C F)=Srep sr := by
    funext j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
      by_cases h3 : j=3 <;> by_cases h4 : j=4 <;> by_cases h5 : j=5 <;>
      simp [cutS,sr,InitialEmbedding.sImage,canonicalInclusion,Srep,dCut,ATG.GrammarCut.literalGrammar,wCertCut,tCut,bCut,GG,
        h0,h1,h2,h3,h4,h5,hg,hc] <;> rfl
  rw [hn,hs,bounded_los]
  have hp (i : Nat) : Eval stdModel (natAt nr i) (strAt sr i) p ↔
      Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) (f i))
        (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) (c i) (g i)) p := by
    have hn' : natAt nr i=nEnv (Q i) (Wd i) (Rn i) 0 (Z i) (f i) := by
      funext j
      by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
        by_cases h3 : j=3 <;> by_cases h4 : j=4 <;> simp [natAt,nr,nEnv,h0,h1,h2,h3,h4]
    have hs' : strAt sr i=sEnv (DD i) (GG i) (WW i) (TT i) (BB i) (c i) (g i) := by
      funext j
      by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
        by_cases h3 : j=3 <;> by_cases h4 : j=4 <;> by_cases h5 : j=5 <;>
        simp [strAt,sr,sEnv,h0,h1,h2,h3,h4,h5]
    rw [hn',hs']
  exact ⟨fun h=>h.mono fun i hi=>(hp i).mp hi,fun h=>h.mono fun i hi=>(hp i).mpr hi⟩

theorem cut_arbitrary_agrees (a : canonicalCut.Num) (C F : canonicalCut.Str)
    (hm : Marked canonicalCut a F)
    (hcyk : Eval canonicalCut (cutN a) (cutS C F) cyk) :
    Eval canonicalCut (cutN a) (cutS C F) agrees := by
  obtain ⟨f,hf⟩ := exists_seq a.val
  obtain ⟨c,hc⟩ := Quotient.exists_rep C.val
  obtain ⟨g,hg⟩ := Quotient.exists_rep F.val
  change ofStrings c=C.val at hc
  change ofStrings g=F.val at hg
  have hm' : Eval canonicalCut (cutN a) (cutS C F) marked := hm
  have hmark := (cut_eval_coordinates marked a C F f c g hf hc hg).mp hm'
  have hy := (cut_eval_coordinates cyk a C F f c g hf hc hg).mp hcyk
  have hh : ∀ᶠ i in (U : Filter Nat), f i<2^(ATG.PowerGrammarHorizon.depth i+1) := by
    obtain ⟨k,hk⟩ := a.property
    have he := (leM_seq f _).mp (hf ▸ hk)
    exact (he.and (ATG.PowerGrammarHorizon.polynomial_below_grammar_horizon k)).mono fun i h=>h.1.trans_lt h.2
  apply (cut_eval_coordinates agrees a C F f c g hf hc hg).mpr
  exact ((hmark.and hy).and hh).mono fun i h=>by
    have hF := (marker_standard _ _ _ _ _ _ _ _ _ _ _ _ _).mp h.1.1
    let n := f i
    let F' := g i
    let C' := c i
    let R := gRules (ATG.PowerGrammarHorizon.depth i)
    let X := ATG.GrammarCYK.table (Q i) n R F'
    have hrel := ruleTables_correct (Q i) R
    have hC := (cyk_standard _ _ _ _ _ _ _ _ _ _ _ _ _ R (by omega) hrel).mp h.1.2
    have hlen : n≤F'.length := by dsimp [n,F']; omega
    have hX : Check (Q i) n R F' X := ATG.GrammarCYK.table_check _ _ _ _ hlen
      (fun r hr=>gRules_valid _ r hr (depth_pos i))
    have hbundle := bundle_coordinate i n F' hF.1 hF.2 h.2
    have hAgreeX : Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
        (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) X F') agrees := hbundle.2.2.2
    have hrootEq :
        Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
          (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) C' F') root ↔
        Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
          (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) X F') root := by
      rw [root_standard,root_standard]
      constructor
      · rintro (h0|⟨hn,hb⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨hn,(ATG.GrammarBounded.Check.unique hC hX 0 0 n (by unfold Q; omega) hn (Nat.le_refl _)).mp hb⟩
      · rintro (h0|⟨hn,hb⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨hn,(ATG.GrammarBounded.Check.unique hC hX 0 0 n (by unfold Q; omega) hn (Nat.le_refl _)).mpr hb⟩
    have ht1 := target_standard (Q i) (Wd i) (Rn i) 0 (Z i) n
      (DD i) (GG i) (WW i) (TT i) (BB i) C' F'
    have ht2 := target_standard (Q i) (Wd i) (Rn i) 0 (Z i) n
      (DD i) (GG i) (WW i) (TT i) (BB i) X F'
    have hA := hrootEq.trans ((show _ ↔ _ from ⟨hAgreeX.1,hAgreeX.2⟩).trans (ht2.trans ht1.symm))
    exact ⟨hA.mp,hA.mpr⟩

theorem cut_fail_false : ¬FailProp canonicalCut := by
  intro h
  obtain ⟨a,F,C,hm,hcyk,hbad⟩ := h qCut wCut mCut eCut zCut dCut
    ATG.GrammarCut.literalGrammar wCertCut tCut bCut cut_valid
  exact hbad (cut_arbitrary_agrees a C F hm hcyk)

theorem N_fail_TV0_independent :
    ¬Provable TV0Axiom N_fail ∧ ¬Provable TV0Axiom (.not N_fail) := by
  constructor
  · exact countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _=>eCut)
      (fun _=>emptyMarked) (fun h=>cut_fail_false ((N_fail_semantics _ _ _).mp h))
  · exact countermodel_nonproof stdCanonical std_satisfies_TV0 (fun _=>stdCanonical.zero)
      (fun _=>⟨[],Or.inl rfl⟩) (fun h=>h ((N_fail_semantics _ _ _).mpr std_fail_true))

theorem N_fail_V0_independent :
    ¬Provable V0.Axiom N_fail ∧ ¬Provable V0.Axiom (.not N_fail) := by
  constructor
  · exact countermodel_nonproof canonicalCut canonicalCut_satisfies_V0 (fun _=>eCut)
      (fun _=>emptyMarked) (fun h=>cut_fail_false ((N_fail_semantics _ _ _).mp h))
  · exact countermodel_nonproof stdCanonical std_satisfies_V0 (fun _=>stdCanonical.zero)
      (fun _=>⟨[],Or.inl rfl⟩) (fun h=>h ((N_fail_semantics _ _ _).mpr std_fail_true))

#print axioms std_fail_true
#print axioms cut_eval_coordinates
#print axioms cut_arbitrary_agrees
#print axioms cut_fail_false
#print axioms N_fail_TV0_independent
#print axioms N_fail_V0_independent
end
end ATG.GrammarClosed
