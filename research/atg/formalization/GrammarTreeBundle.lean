import GrammarParseCorrect

namespace ATG.GrammarTreeBundle
open ATG.TwoSorted ATG.GrammarRecords ATG.GrammarCYK ATG.GrammarArbitraryCYK
open ATG.GrammarParsePacked ATG.GrammarParseCorrect ATG.GrammarParseFormula
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.GrammarBundle ATG.GrammarBundleCut
open ATG.GrammarRuleProjection ATG.MonotoneTV0 ATG.NonstandardArithmetic
open ATG.GrammarCut ATG.PowerGrammarHorizon Filter

def treeN : NSub := fun i=>if i=0 then .var 1 else if i=1 then .var 6 else .var 0
def treeS : SSub := fun i=>if i=0 then 5 else if i=1 then 6 else if i=2 then 3 else 4

/-- Same grammar bundle environments as before; string slot 5 now holds
the packed parse tree. The node count N is bounded by 2n, and the literal
parse matrix enforces N+1=2n. Empty input is start epsilon only. -/
def tree : Formula :=
  .or (.and (.eq (.var 5) .zero) (.eq (.var 3) .one))
    (.someLE (.mul (.add .one .one) (.var 5)) (subBound treeN treeS parseMatrix))

theorem tree_standard (q w m e z n : Nat) (D G W T B P F : List Bool) :
    Eval stdModel (nEnv q w m e z n) (sEnv D G W T B P F) tree ↔
      (n=0 ∧ e=1) ∨ ∃ N≤2*n,Eval stdModel
        (ATG.GrammarParseFormula.numEnv q n N) (ATG.GrammarParseFormula.strEnv P F T B) parseMatrix := by
  simp only [tree,Eval,eval_subBound]
  have hn (N : Nat) : subNEnv stdModel (push N (nEnv q w m e z n)) (sEnv D G W T B P F) treeN =
      ATG.GrammarParseFormula.numEnv q n N := by
    funext j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;>
      simp [subNEnv,treeN,nEnv,ATG.GrammarParseFormula.numEnv,evalTerm,push,h0,h1]
  have hs : subSEnv stdModel (sEnv D G W T B P F) treeS =
      ATG.GrammarParseFormula.strEnv P F T B := by
    funext j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
      simp [subSEnv,treeS,sEnv,ATG.GrammarParseFormula.strEnv,h0,h1,h2,Function.comp_def]
  simp only [hn,hs]
  rfl

theorem tree_nonempty_sound {q w m e z n : Nat} {D G W T B P F : List Bool} {rs : List Rule}
    (hn : 0<n) (hF : n≤F.length) (hR : RuleRelation q rs T B)
    (h : Eval stdModel (nEnv q w m e z n) (sEnv D G W T B P F) tree) :
    Derive rs 0 (F.take n) := by
  rcases (tree_standard _ _ _ _ _ _ _ _ _ _ _ _ _).mp h with ⟨he,_⟩|⟨N,hN,hP⟩
  · omega
  · exact parse_sound hF hR hP

theorem tree_complete {q w m e z n : Nat} {D G W T B F : List Bool} {rs : List Rule}
    (hv : ∀ r∈rs,ValidRule q r) (hF : n≤F.length) (hR : RuleRelation q rs T B)
    (hd : Derive rs 0 (F.take n)) :
    ∃ P : List Bool,Canon P ∧ P.length≤ idx (2*n) 6 (cap q n (2*n))+1 ∧
      Eval stdModel (nEnv q w m e z n) (sEnv D G W T B P F) tree := by
  obtain ⟨N,P,hN,hP,hl,h⟩ := parse_complete hv hF hR hd
  have hbound : idx N 6 (cap q n N)≤ idx (2*n) 6 (cap q n (2*n)) :=
    pair_monotone (pair_monotone (by omega) (Nat.le_refl _)) (by unfold cap; omega)
  exact ⟨P,hP,by omega,(tree_standard _ _ _ _ _ _ _ _ _ _ _ _ _).mpr (Or.inr ⟨N,by omega,h⟩)⟩

theorem coordinate_tree_sound (i n : Nat) (P F : List Bool)
    (hm : F.length=n+1 ∧ rawBit n F)
    (h : Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
      (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) P F) tree) :
    Eval stdModel (fun _=>n) (fun _=>F) P2Raw := by
  have hn : 0<n := by
    rcases (tree_standard _ _ _ _ _ _ _ _ _ _ _ _ _).mp h with ⟨_,he⟩|⟨N,_,hP⟩
    · omega
    · exact ((parseMatrix_standard _ _ _ _ _ _ _).mp hP).1
  have hd := tree_nonempty_sound hn (by omega) (ruleTables_correct (Q i) (gRules (depth i))) h
  have hr : recognizes (code (depth i)) F n :=
    ⟨hm.1,hm.2,Q i,false,gRules (depth i),code_decodes _ (depth_pos i),Or.inr hd⟩
  obtain ⟨h1,h2,⟨k,hk,hk'⟩,h3⟩ := (grammar_recognition _ _ _ (depth_pos i)).mp hr
  exact (P2Raw_standard _ _).mpr ⟨h1,h2,⟨k,hk'⟩,h3⟩

theorem coordinate_tree_complete (i n : Nat) (F : List Bool)
    (horizon : n< 2^(depth i+1))
    (hp : Eval stdModel (fun _=>n) (fun _=>F) P2Raw) :
    ∃ P : List Bool,Canon P ∧ P.length≤ idx (2*n) 6 (cap (Q i) n (2*n))+1 ∧
      Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
        (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) P F) tree := by
  obtain ⟨h1,h2,⟨k,hk⟩,h3⟩ := (P2Raw_standard _ _).mp hp
  have hk' : k≤depth i := by
    by_contra h
    have he := Nat.pow_le_pow_right (by decide : 0<2) (show depth i+1≤k by omega)
    omega
  have hr := (grammar_recognition _ _ _ (depth_pos i)).mpr ⟨h1,h2,⟨k,hk',hk⟩,h3⟩
  obtain ⟨hF,hm,q,eps,rs,hd,hmem⟩ := hr
  rw [code_decodes _ (depth_pos i)] at hd
  simp only [Option.some.injEq,Prod.mk.injEq] at hd
  obtain ⟨rfl,rfl,rfl⟩ := hd
  simp at hmem
  exact tree_complete (fun r hr=>gRules_valid _ r hr (depth_pos i))
    (by omega) (ruleTables_correct (Q i) _) hmem

noncomputable section
theorem cut_tree_equivalent (a : canonicalCut.Num) (F : canonicalCut.Str)
    (hm : ATG.GrammarClosed.Marked canonicalCut a F) :
    Eval canonicalCut (fun _=>a) (fun _=>F) P2Raw ↔
      ∃ P : canonicalCut.Str, Eval canonicalCut (cutN a) (cutS P F) tree := by
  classical
  obtain ⟨f,hf⟩ := exists_seq a.val
  obtain ⟨g,hg⟩ := Quotient.exists_rep F.val
  change ofStrings g=F.val at hg
  have hm' : ∀ᶠ i in (U : Filter Nat), (g i).length=f i+1 ∧ rawBit (f i) (g i) := by
    let p : Formula := .and (.eq (.length 0) (.add (.var 0) .one)) (.bit (.var 0) 0)
    have h := (canonical_absoluteness p (fun _=>a) (fun _=>F)).mp hm
    change Eval ambient (fun _=>a.val) (fun _=>F.val) p at h
    rw [← hf,← hg] at h
    change Eval ambient (Nrep fun _=>f) (Srep fun _=>g) p at h
    exact (bounded_los p (fun _=>f) (fun _=>g)).mp h
  have hP2 : Eval canonicalCut (fun _=>a) (fun _=>F) P2Raw ↔
      ∀ᶠ i in (U : Filter Nat), Eval stdModel (fun _=>f i) (fun _=>g i) P2Raw := by
    have he := canonical_absoluteness P2Raw (fun _=>a) (fun _=>F)
    change _ ↔ Eval ambient (fun _=>a.val) (fun _=>F.val) P2Raw at he
    rw [← hf,← hg] at he
    change _ ↔ Eval ambient (Nrep fun _=>f) (Srep fun _=>g) P2Raw at he
    rw [bounded_los] at he
    exact he
  constructor
  · intro h
    have hh : ∀ᶠ i in (U : Filter Nat), f i< 2^(depth i+1) := by
      obtain ⟨k,hk⟩ := a.property
      exact (((leM_seq f _).mp (hf ▸ hk)).and (polynomial_below_grammar_horizon k)).mono
        fun i h=>h.1.trans_lt h.2
    let good (i : Nat) := Eval stdModel (fun _=>f i) (fun _=>g i) P2Raw ∧ f i< 2^(depth i+1)
    have hex (i : Nat) : ∃ P : List Bool,Canon P ∧ P.length≤ idx (2*f i) 6 (cap (Q i) (f i) (2*f i))+1 ∧
        (good i → Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) (f i))
          (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) P (g i)) tree) := by
      by_cases hi : good i
      · obtain ⟨P,hP,hl,ht⟩ := coordinate_tree_complete i (f i) (g i) hi.2 hi.1
        exact ⟨P,hP,hl,fun _=>ht⟩
      · exact ⟨[],Or.inl rfl,by simp,fun hh=>False.elim (hi hh)⟩
    let ps := fun i=>Classical.choose (hex i)
    have hps (i : Nat) := Classical.choose_spec (hex i)
    have hf' : Poly (ofSeq f) := hf.symm ▸ a.property
    have h2 := poly_mul_seq (fun _=>2) f (std_poly 2) hf'
    have hc := poly_add_seq _ (fun _=>1) (poly_add_seq _ _ (poly_add_seq Q f q_poly hf') h2) (std_poly 1)
    have hidx := poly_pair_seq _ _ (poly_pair_seq _ (fun _=>6) h2 (std_poly 6)) hc
    have hp := poly_length_of_bound ps _ (poly_add_seq _ (fun _=>1) hidx (std_poly 1)) (fun i=>(hps i).2.1)
    let P : canonicalCut.Str := ⟨ofStrings ps,(canonS_rep _).mpr (Filter.Eventually.of_forall fun i=>(hps i).1),hp⟩
    exact ⟨P,(ATG.GrammarClosed.cut_eval_coordinates tree a P F f ps g hf rfl hg).mpr
      (((hP2.mp h).and hh).mono fun i hi=>(hps i).2.2 hi)⟩
  · rintro ⟨P,h⟩
    obtain ⟨ps,hps⟩ := Quotient.exists_rep P.val
    change ofStrings ps=P.val at hps
    have he := (ATG.GrammarClosed.cut_eval_coordinates tree a P F f ps g hf hps hg).mp h
    exact hP2.mpr ((hm'.and he).mono fun i hi=>coordinate_tree_sound i (f i) (ps i) (g i) hi.1 hi.2)

#print axioms tree_standard
#print axioms tree_nonempty_sound
#print axioms tree_complete
#print axioms coordinate_tree_sound
#print axioms coordinate_tree_complete
#print axioms cut_tree_equivalent
end
end ATG.GrammarTreeBundle
