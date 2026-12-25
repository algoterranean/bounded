import GuardedSubpowerWholeTheory

/-! The manuscript's ordinary literal name is zero-based in the checked
wire: name+1 strokes, assignment bit name, cap+2 including marker.
The only missing branch of the previous verifier was the genuine empty
conjunction. Add exactly that branch, retaining malformed rejection.
The actual modulo-prefix hard family has nonempty raw content, so its
terminal appointment obstruction transfers pointwise in bare V0. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace PaperI.OrdinaryVerifier
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open PaperI.ActualDecisionSyntax PaperI.PrefixVerifier PaperI.PrefixReverse
open PaperI.PrefixTokens PaperI.PrefixInternal PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.GuardedModuloCompiler ATG.GuardedAdviceHull
open ATG.GuardedSquareSeed ATG.GuardedSubpowerDiagonal
open ATG.GuardedAdviceAppointment ATG.GuardedAdvicePrograms
open PaperI.AdviceTheory PaperI.AdviceGrant PaperI.SubpowerAvoidance
open ATGPaperIIIModTheory
noncomputable section

/-- Both inputs are the one-bit true marker, i.e. empty raw words. -/
def emptyCase : Formula :=
  .and (.eq (.length 0) .one) (.and (.bit .zero 0)
    (.and (.eq (.length 1) .one) (.bit .zero 1)))

def ordinaryRawVerifierFormula : Formula :=
  .or actualRawVerifierFormula emptyCase

def OrdinarySatI (M : Model) (V : M.Str) : Prop :=
  ∃ A : M.Str,Eval M (fun _=>M.zero) (rawInputs M V A) ordinaryRawVerifierFormula

theorem ordinary_eval_nonempty (M : Model) (V A : M.Str)
    (hn : M.length V≠M.one) (n : NEnv M) :
    Eval M n (rawInputs M V A) ordinaryRawVerifierFormula ↔
    Eval M n (rawInputs M V A) actualRawVerifierFormula := by
  change (_ ∨ (M.length V=M.one ∧ _))↔_
  simp [hn]

theorem ordinary_sat_nonempty (M : Model) (V : M.Str)
    (hn : M.length V≠M.one) (n : NEnv M) :
    OrdinarySatI M V ↔ ∃ A : M.Str,Eval M n (rawInputs M V A) actualRawVerifierFormula := by
  have h := exists_congr (fun A : M.Str=>ordinary_eval_nonempty M V A hn (fun _=>M.zero))
  unfold OrdinarySatI
  exact h.trans (rawSat_numericI M V n)

/-- Exact common compiler output is nonempty in every actual V0 model;
the fixed ten-token unit prefix plus final reserved token are retained. -/
theorem marker_addr_nonzero (M : Model) (H : Satisfies M V0.Axiom)
    (s : SEnv M) (rows L : M.Num) :
    MMarkerAddr M rows L≠M.zero := by
  let F:=basic_facts M H s
  let Nn:=MTokenCount M rows L
  have h1 : M.le M.one Nn := by
    have h : M.le M.one (nv M 11) := by
      rw [←nv_one F H s];exact nv_le F 1 11 (by decide)
    exact le_trans F H s _ _ _ h (F.B8 _ _)
  have h3 : M.le M.one (nv M 3) := by
    rw [←nv_one F H s];exact nv_le F 1 3 (by decide)
  have hmul:=mul_mono F H s M.one (nv M 3) Nn h3
  rw [mul_comm F H s M.one Nn,mul_oneI F H s] at hmul
  have hge : M.le M.one (MMarkerAddr M rows L) := le_trans F H s _ _ _ h1 hmul
  intro he
  rw [he] at hge
  exact one_ne_zero F H s (F.B7 _ _ hge (F.B9 _))

theorem mRaw_nonempty (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) :
    M.length (mRaw M H q t X)≠M.one := by
  let F:=basic_facts M H (fun _=>X)
  obtain ⟨hlen,_⟩:=mRaw_data M H q t X
  intro he
  have hn := hlen.symm.trans he
  have hz : suc M M.zero=M.one := by unfold suc; exact zero_add F H (fun _=>X) _
  rw [←hz] at hn
  have he' := F.B2 _ _ hn
  exact marker_addr_nonzero M H (fun _=>X) _ _ he'

def ordinaryRawSatFull : FullFormula :=
  .someS (.bounded (subBound (fun _=>.zero) (fun i=>if i=0 then 1 else 0) ordinaryRawVerifierFormula))

theorem ordinaryRawSatFull_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s ordinaryRawSatFull↔OrdinarySatI M (s 0) := by
  unfold ordinaryRawSatFull OrdinarySatI
  simp only [Holds,eval_subBound]
  constructor <;> rintro ⟨A,h⟩ <;> refine ⟨A,?_⟩
  all_goals
    have he : subSEnv M (push A s) (fun i=>if i=0 then 1 else 0)=rawInputs M (s 0) A := by
      funext i;by_cases hi : i=0 <;> simp [subSEnv,Function.comp_def,rawInputs,push,hi]
    simpa [subNEnv,ATG.TwoSorted.evalTerm,he] using h

def OrdinaryUDecI (M : Model) : Prop :=
  ∃ A : M.Str,ValidDecCodeI M A∧
    ∀ V : M.Str,RawValidI M V→
      (TerminalI M true A V∧OrdinarySatI M V)∨(TerminalI M false A V∧¬OrdinarySatI M V)

def OrdinaryUDecFormula : FullFormula :=
  .someS (.and validDecCodeFull
    (.allS (.implies (.bounded rawValidCNFFormula)
      (.or (.and (terminalFull true) ordinaryRawSatFull)
        (.and (terminalFull false) (.not ordinaryRawSatFull))))))

theorem OrdinaryUDecFormula_sem (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Holds M n s OrdinaryUDecFormula↔OrdinaryUDecI M := by
  unfold OrdinaryUDecFormula OrdinaryUDecI
  simp only [Holds,validDecCodeFull_semI,rawValidCNFFormula_semI M H,terminalFull_semI,ordinaryRawSatFull_sem,push]

def OrdinaryTDecI (M : Model) : Prop :=
  ∃ A : M.Str,∃ d : M.Num,M.le M.one d∧ValidDecCodeI M A∧
    ∀ V : M.Str,MarkedI M V→
      (ClockedTerminalI M true A V d∧OrdinarySatI M V)∨(ClockedTerminalI M false A V d∧¬OrdinarySatI M V)

def OrdinaryTDecFormula : FullFormula :=
  .someS (.someN (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
    (.allS (.implies (.bounded markedFormula)
      (.or (.and (clockedTerminalFull true) ordinaryRawSatFull)
        (.and (clockedTerminalFull false) (.not ordinaryRawSatFull))))))))

theorem OrdinaryTDecFormula_sem (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Holds M n s OrdinaryTDecFormula↔OrdinaryTDecI M := by
  unfold OrdinaryTDecFormula OrdinaryTDecI
  simp only [Holds,validDecCodeFull_semI,markedFormula_semI M H,clockedTerminalFull_semI,ordinaryRawSatFull_sem,push,Eval,ATG.TwoSorted.evalTerm]

theorem ordinary_TDec_UDec (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Holds M n s OrdinaryTDecFormula→Holds M n s OrdinaryUDecFormula := by
  rw [OrdinaryTDecFormula_sem _ H,OrdinaryUDecFormula_sem _ H]
  rintro ⟨A,d,hd,hvalid,h⟩
  refine ⟨A,hvalid,?_⟩
  intro V hV
  rcases h V (rawValid_markedI M V hV) with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact Or.inl ⟨clockedTerminal_forgetI M true A V d ht,hs⟩
  · exact Or.inr ⟨clockedTerminal_forgetI M false A V d ht,hs⟩

theorem ordinary_refute_family (M : Model) (H : Satisfies M V0.Axiom)
    (C : M.Num→M.Str) (bound : M.Num)
    (hvalid : ∀ j,M.le j bound→RawValidI M (C j))
    (hne : ∀ j,M.le j bound→M.length (C j)≠M.one)
    (hnon : ¬∃ E : M.Str,∀ j,M.le j bound→∃ v : Bool,
      PaperI.TerminalAmbient.Verdict M E (C j) v∧
      (v=true↔∃ A : M.Str,Eval M (fun _=>j) (rawInputs M (C j) A) actualRawVerifierFormula))
    (n : NEnv M) (s : SEnv M) : ¬Holds M n s OrdinaryUDecFormula := by
  intro h
  obtain ⟨E,hvalidE,hE⟩:=(OrdinaryUDecFormula_sem _ H _ _).mp h
  apply hnon
  refine ⟨E,?_⟩
  intro j hj
  have he:=ordinary_sat_nonempty M (C j) (hne j hj) (fun _=>j)
  rcases hE (C j) (hvalid j hj) with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact ⟨true,(terminalI_verdictI M true E (C j)).mp ht,by simp [he.mp hs]⟩
  · exact ⟨false,(terminalI_verdictI M false E (C j)).mp ht,
      ⟨fun h=>False.elim (Bool.false_ne_true h),fun h=>False.elim (hs (he.mpr h))⟩⟩

theorem ordinary_actual_full_subpower_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ∃ G : AdviceSeed,G.m=p ∧ Satisfies (hull G) (theory p subpowerGuards) ∧
      (∀ n s,¬Holds (hull G) n s OrdinaryUDecFormula) ∧
      (∀ n s,¬Holds (hull G) n s OrdinaryTDecFormula) := by
  let H:=diagonalCap guardSample
  have hH : SubpowerCap H := diagonalCap_subpower guardSample guardSample_subpower
  have hf:=actual_square_finite p q hpq H hH
  obtain ⟨x,ts,hx,_,ha,hfail,hsel⟩:=sq_genuine_seed p q H hf (standardFamily (B:=1) (q:=q))
  let G:=sqSeed p H x ts
  have hgrowth:=sq_growth p H x ts hx ha
  have hm : 0<G.m := (Fact.out : Nat.Prime p).pos
  have hcap : ∀ g,subpowerGuards g→CapAdequate G g := by
    intro g hg
    exact adequate_of_envelope G hgrowth g (chosenEnvelope g) (chosenEnvelope_correct g hg)
      (sq_cap_chosen p x ts hx g)
  have hV:=actual_satisfies_V0 G
  have hnon : ∀ n s,¬Holds (hull G) n s OrdinaryUDecFormula := by
    intro n s
    exact ordinary_refute_family (hull G) hV (prefixFamily G q) (namedNum G (sqTProg q))
      (fun j _=>mCompiler_valid _ hV q j (inputStr G))
      (fun j _=>mRaw_nonempty _ hV q j (inputStr G))
      (sq_raw_terminal_nonexistence p H (Fact.out : Nat.Prime q).pos x ts hx hfail hsel) n s
  exact ⟨G,rfl,hull_satisfies_theory G hm subpowerGuards hcap,hnon,
    fun n s h=>hnon n s (ordinary_TDec_UDec _ hV n s h)⟩

theorem ordinary_actual_full_subpower_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬Provable (theory p subpowerGuards) OrdinaryUDecFormula ∧
    ¬Provable (theory p subpowerGuards) OrdinaryTDecFormula := by
  obtain ⟨G,_,hT,hU,hnoT⟩:=ordinary_actual_full_subpower_countermodel p q hpq
  let n : NEnv (hull G):=fun _=>(hull G).zero
  let s : SEnv (hull G):=fun _=>defaultStr G
  exact ⟨countermodel_nonproof _ hT n s (hU n s),countermodel_nonproof _ hT n s (hnoT n s)⟩

#print axioms ordinary_eval_nonempty
#print axioms ordinary_sat_nonempty
#print axioms marker_addr_nonzero
#print axioms mRaw_nonempty
#print axioms ordinaryRawSatFull_sem
#print axioms OrdinaryUDecFormula_sem
#print axioms OrdinaryTDecFormula_sem
#print axioms ordinary_TDec_UDec
#print axioms ordinary_refute_family
#print axioms ordinary_actual_full_subpower_countermodel
#print axioms ordinary_actual_full_subpower_nonproof
end
end PaperI.OrdinaryVerifier
