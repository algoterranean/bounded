import GrammarNamedModel

/-! Actual closed named-function N_term sentence in the polynomial-output
universal expansion, with genuine executable named decisions. -/
namespace ATG.GrammarNamedSentence
open ATG.GrammarNamedModel ATG.GrammarCYKAlgorithm ATG.GrammarRecords ATG.GrammarCYK
open ATG.GrammarCut ATG.PowerGrammarHorizon ATG.GrammarBundleCut
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped FirstOrder
noncomputable section

def varT {n : Nat} (i : Fin n) : Lang.Term (Empty ⊕ Fin n) := .var (.inr i)
def oneT {n : Nat} : Lang.Term (Empty ⊕ Fin n) := .func oneOp Fin.elim0
def validBody : Lang.BoundedFormula Empty 1 := (Functions.apply₁ (L:=Lang) validOp (varT 0)).bdEqual oneT
def agreeBody : Lang.BoundedFormula Empty 2 :=
  ((Functions.apply₁ (L:=Lang) markedOp (varT 1)).bdEqual oneT).imp
    ((Functions.apply₂ (L:=Lang) cykOp (varT 0) (varT 1)).bdEqual (Functions.apply₁ (L:=Lang) powOp (varT 1)))
def N_term : Lang.Sentence := ((validBody ⊓ agreeBody.all).ex).not

def NamedTotal (V : Type) [Lang.Structure V] : Prop :=
  ∃ G : V,funMap (L:=Lang) validOp ![G]=funMap (L:=Lang) oneOp Fin.elim0 ∧
    ∀ F : V,funMap (L:=Lang) markedOp ![F]=funMap (L:=Lang) oneOp Fin.elim0 →
      funMap (L:=Lang) cykOp ![G,F]=funMap (L:=Lang) powOp ![F]

theorem N_term_semantics (V : Type) [Lang.Structure V] :
    V ⊨ N_term ↔ ¬NamedTotal V := by
  change BoundedFormula.Realize N_term (default : Empty→V) (default : Fin 0→V) ↔ _
  unfold N_term
  simp only [BoundedFormula.realize_not,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,validBody,agreeBody,
    BoundedFormula.realize_bdEqual,Term.realize_functions_apply₁,Term.realize_functions_apply₂,
    oneT,varT,Term.realize_func,Term.realize_var]
  have he (k : Nat) (v : Empty ⊕ Fin k→V) :
      (fun i : Fin 0=>Term.realize v (Fin.elim0 i : Lang.Term (Empty ⊕ Fin k))) =
        (Fin.elim0 : Fin 0→V) := by
    funext i; exact Fin.elim0 i
  have h0 (x : V) : (Fin.snoc (α:=fun _ : Fin 1=>V) (default : Fin 0→V) x) 0=x := by
    exact Fin.snoc_last _ _
  have h1 (x y : V) : (Fin.snoc (α:=fun _ : Fin 2=>V) (Fin.snoc (α:=fun _ : Fin 1=>V) (default : Fin 0→V) x) y) 0=x := by
    rw [Fin.snoc_apply_zero,h0]
  have h2 (x y : V) : (Fin.snoc (α:=fun _ : Fin 2=>V) (Fin.snoc (α:=fun _ : Fin 1=>V) (default : Fin 0→V) x) y) 1=y := by
    exact Fin.snoc_last _ _
  simp only [Sum.elim_inr,he,h0,h1,h2,NamedTotal]

theorem oneU_eq : funMap (L:=Lang) oneOp Fin.elim0=oneU := by
  have h := funMap_seq oneOp (Fin.elim0 : Fin 0→Nat→Val)
  have he : (fun j : Fin 0=>vSeq ((Fin.elim0 : Fin 0→Nat→Val) j))=Fin.elim0 := by
    funext j; exact Fin.elim0 j
  rw [he] at h
  exact h

theorem boolVal_eq_one (b : Bool) : boolVal b=Sum.inl 1 ↔ b=true := by cases b <;> decide

theorem standard_named_false : ¬NamedTotal Val := by
  rintro ⟨G,hg,hall⟩
  change boolVal (validRun G)=Sum.inl 1 at hg
  have hvalid := (boolVal_eq_one _).mp hg
  cases G with
  | inl x => simp [validRun] at hvalid
  | inr G =>
    cases hd : decodeGrammar G.val with
    | none => simp [validRun,hd] at hvalid
    | some p =>
      obtain ⟨q,eps,rs⟩ := p
      obtain ⟨n,F,C,hn,hF,hC,hl,hm,hCheck,hbad⟩ :=
        ATG.GrammarLowerStandard.decoded_CYK_error G.val q eps rs hd
      let F' : Val := .inr ⟨F,hF⟩
      have hm' : funMap (L:=Lang) markedOp ![F']=funMap (L:=Lang) oneOp Fin.elim0 := by
        change boolVal (markedRun F')=Sum.inl 1
        apply (boolVal_eq_one _).mpr
        change decide (0<F.length)=true
        exact decide_eq_true (by omega)
      have he := hall F' hm'
      change boolVal (cykMember G.val F (F.length-1))=boolVal (power2Raw F (F.length-1)) at he
      have hn' : F.length-1=n := by omega
      rw [hn'] at he
      have he' : cykMember G.val F n=power2Raw F n := by
        cases hc : cykMember G.val F n <;> cases hp : power2Raw F n <;> simp_all [boolVal]
      have hr := (decisions_agree G.val F n).mp he'
      have hv := ATG.GrammarLowerStandard.decodeGrammar_valid G.val q eps rs hd
      let X := ATG.GrammarCYK.table q n rs F
      have hX : Check q n rs F X := ATG.GrammarCYK.table_check _ _ _ _ (by omega) hv.2
      have hEq := ATG.GrammarBounded.Check.unique hCheck hX 0 0 n hv.1 hn (Nat.le_refl _)
      have hD : bitAt X 0 0 n ↔ Derive rs 0 (F.take n) := by
        simpa [X,slice] using ATG.GrammarCYK.table_value q n rs F 0 0 n hv.1 hn (Nat.le_refl _)
      have hRec : Derive rs 0 (F.take n) ↔ recognizes G.val F n := by
        constructor
        · intro hp; exact ⟨hl,hm,q,eps,rs,hd,Or.inr hp⟩
        · rintro ⟨_,_,q',eps',rs',hD',hmem⟩
          rw [hd] at hD'
          have hh := Option.some.inj hD'
          simp only [Prod.mk.injEq] at hh
          obtain ⟨rfl,rfl,rfl⟩ := hh
          rcases hmem with ⟨he,_⟩|he
          · omega
          · exact he
      exact hbad (hEq.trans (hD.trans (hRec.trans hr)))

def GSeq (i : Nat) : Val := .inr ⟨code (depth i),code_canon _⟩

theorem Gsmall : Small (vSeq GSeq) := literal_grammar_retained

def GCut : Cut := ⟨vSeq GSeq,Gsmall⟩
theorem std_small (v : Val) : Small (vStd v) := std_poly _

instance : Nonempty Cut := ⟨⟨vStd (.inl 0),std_small _⟩⟩

theorem cut_named_total : NamedTotal Cut := by
  refine ⟨GCut,?_ ,?_⟩
  · apply Subtype.ext
    change apply1 validOp (vSeq GSeq)=funMap (L:=Lang) oneOp Fin.elim0
    rw [apply1_seq,oneU_eq]
    apply Quotient.sound
    apply Filter.Eventually.of_forall
    intro i
    change boolVal (validRun (GSeq i))=Sum.inl 1
    apply (boolVal_eq_one _).mpr
    simp [GSeq,validRun,code_decodes _ (depth_pos i)]
  · intro F hm
    obtain ⟨fs,hfs⟩ := Quotient.exists_rep F.val
    change vSeq fs=F.val at hfs
    have hm' := congrArg Subtype.val hm
    change apply1 markedOp F.val=funMap (L:=Lang) oneOp Fin.elim0 at hm'
    rw [← hfs,apply1_seq,oneU_eq] at hm'
    have hm'' : ∀ᶠ i in (U : Filter Nat), markedRun (fs i)=true := by
      have he := Quotient.exact hm'
      exact he.mono fun i h=>(boolVal_eq_one _).mp h
    have hsmall : Poly (ofSeq fun i=>GrammarNamedModel.measure (fs i)) := by
      have h : Small (vSeq fs) := hfs.symm ▸ F.property
      exact h
    obtain ⟨k,hk⟩ := hsmall
    have hh := ((leM_seq _ _).mp hk).and (polynomial_below_grammar_horizon k)
    apply Subtype.ext
    change apply2 cykOp (vSeq GSeq) F.val=apply1 powOp F.val
    rw [← hfs,apply2_seq,apply1_seq]
    apply Quotient.sound
    exact (hm''.and hh).mono fun i h=>by
      cases he : fs i with
      | inl x => simp [he,markedRun] at h
      | inr s =>
        have hs : 0<s.val.length := by simpa [he,markedRun] using h.1
        let n := s.val.length-1
        have hn : s.val.length=n+1 := by dsimp [n]; omega
        have hbit : rawBit n s.val := by
          have hlast := last_bit_of_canon s.val s.property (List.ne_nil_of_length_pos hs)
          exact hlast
        have hmeas : GrammarNamedModel.measure (fs i)=s.val.length := by simp [he,GrammarNamedModel.measure]
        have horizon : n<2^(depth i+1) := by dsimp [n]; omega
        have hRec : recognizes (code (depth i)) s.val n ↔
            ATG.TwoSorted.Eval stdModel (fun _=>n) (fun _=>s.val) P2Raw := by
          rw [grammar_recognition _ _ _ (depth_pos i),P2Raw_standard]
          constructor
          · rintro ⟨h1,h2,⟨j,hj,hj'⟩,h3⟩
            exact ⟨h1,h2,⟨j,hj'⟩,h3⟩
          · rintro ⟨h1,h2,⟨j,hj⟩,h3⟩
            refine ⟨h1,h2,⟨j,?_,hj⟩,h3⟩
            by_contra h'
            have hp := Nat.pow_le_pow_right (by decide : 0<2) (show depth i+1≤j by omega)
            omega
        have hdec := (decisions_agree (code (depth i)) s.val n).mpr hRec
        change boolVal (cykRun (GSeq i) (fs i))=boolVal (p2Run (fs i))
        rw [he]
        exact congrArg boolVal hdec

theorem std_Nterm : Val ⊨ N_term := (N_term_semantics _).mpr standard_named_false
theorem cut_Nterm_false : ¬Cut ⊨ N_term := fun h=>(N_term_semantics _).mp h cut_named_total

theorem N_term_semantic_independent : ¬(UT ⊨ᵇ N_term) ∧ ¬(UT ⊨ᵇ N_term.not) := by
  letI := cut_models_UT
  constructor
  · intro h; exact cut_Nterm_false ((Theory.models_sentence_iff.mp h) (Theory.ModelType.of UT Cut))
  · intro h
    have he := (Theory.models_sentence_iff.mp h) (Theory.ModelType.of UT Val)
    exact he std_Nterm

#print axioms N_term_semantics
#print axioms oneU_eq
#print axioms boolVal_eq_one
#print axioms standard_named_false
#print axioms Gsmall
#print axioms std_small
#print axioms cut_named_total
#print axioms std_Nterm
#print axioms cut_Nterm_false
#print axioms N_term_semantic_independent
end
end ATG.GrammarNamedSentence
