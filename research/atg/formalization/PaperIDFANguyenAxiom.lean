import PaperIDFANguyenTotalRead

/-! Exact two-sorted old-language spelling of the published Nguyen
SinglePATH axiom (2008 thesis, Definition 3.33, with its displayed
deltaSinglePath from Proposition 3.32). The bounded seq terms are
eliminated using Definition 2.20. The empty-string branch is expressed
by length zero, as usual under the V0 string axioms. -/
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def NgPathStep (M : Model) (E P : M.Str) (t : M.Num) : Prop :=
  ∃ u v,SeqRead M P t u∧SeqRead M P (suc M t) v∧nBit M E u v

def NgDelta (M : Model) (a : M.Num) (E P : M.Str) : Prop :=
  (¬NgGraph M a E→M.length P=M.zero)∧
  (NgGraph M a E→SeqRead M P M.zero M.zero∧
    ∀ t,strict M t a→NgPathStep M E P t)

def NgSinglePATH (M : Model) : Prop :=
  ∀ a E,∃ P : M.Str,M.le (M.length P) (ngPair M a a)∧NgDelta M a E P

def ngStepF (t : E) (graph path : Nat) : P :=
  existsN (len path) fun u=>existsN (len path) fun v=>
    NativeFormula.and (seqReadF t u path)
      (NativeFormula.and (seqReadF (succ t) v path) (bit (ngPairF u v) graph))

def ngDeltaF (a : E) (graph path : Nat) : P :=
  NativeFormula.and (imp (NativeFormula.not (ngGraphF a graph)) (eq (len path) zero))
    (imp (ngGraphF a graph)
      (NativeFormula.and (seqReadF zero zero path)
        (all a fun t=>imp (lt t a) (ngStepF t graph path))))

def ngDeltaFormula : Formula := ngDeltaF (free 0) 1 0 0

def ngSinglePATHFormula : FullFormula :=
  .allN (.allS (.someS (.bounded
    ((NativeFormula.and (le (len 0) (ngPairF (free 0) (free 0)))
      (ngDeltaF (free 0) 1 0)) 0))))

/-- A bound-included version of NgDelta uses explicit existential bounds
for the eliminated numeric seq terms; this is true even without a model
theory hypothesis. -/
def NgDeltaBounded (M : Model) (a : M.Num) (E P : M.Str) : Prop :=
  (¬NgGraph M a E→M.length P=M.zero)∧
  (NgGraph M a E→SeqRead M P M.zero M.zero∧
    ∀ t,strict M t a→∃ u v,M.le u (M.length P)∧M.le v (M.length P)∧
      SeqRead M P t u∧SeqRead M P (suc M t) v∧nBit M E u v)

def stepFormula : Formula := ngStepF (free 0) 1 0 0

theorem ng_step_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s stepFormula↔∃ u v,M.le u (M.length (s 0))∧M.le v (M.length (s 0))∧
      SeqRead M (s 0) (n 0) u∧SeqRead M (s 0) (suc M (n 0)) v∧nBit M (s 1) u v := by
  -- A direct, finite old-language reduction of the nested seq graph formulas.
  simp only [stepFormula,ngStepF,seqReadF,SeqRead,nBit,ngPairF,ngPair,ngBase,
    existsN,all,free,len,eq,lt,le,bit,add,mul,succ,one,imp,NativeFormula.and,NativeFormula.or,
    NativeFormula.not,Eval,evalTerm,push,suc,strict]
  constructor
  · rintro ⟨u,hu,v,hv,hU,hV,hE⟩
    refine ⟨u,v,hu,hv,?_ ,?_,hE⟩
    · rcases hU with ⟨hL,hB,hN⟩|⟨hN,he⟩
      · exact Or.inl ⟨hL,hB,fun z hz=>hN z hz.1 hz⟩
      · exact Or.inr ⟨fun z hz=>hN z hz.1 hz,he⟩
    · rcases hV with ⟨hL,hB,hN⟩|⟨hN,he⟩
      · exact Or.inl ⟨hL,hB,fun z hz=>hN z hz.1 hz⟩
      · exact Or.inr ⟨fun z hz=>hN z hz.1 hz,he⟩
  · rintro ⟨u,v,hu,hv,hU,hV,hE⟩
    refine ⟨u,hu,v,hv,?_,?_,hE⟩
    · rcases hU with ⟨hL,hB,hN⟩|⟨hN,he⟩
      · exact Or.inl ⟨hL,hB,fun z _ hz=>hN z hz⟩
      · exact Or.inr ⟨fun z _ hz=>hN z hz,he⟩
    · rcases hV with ⟨hL,hB,hN⟩|⟨hN,he⟩
      · exact Or.inl ⟨hL,hB,fun z _ hz=>hN z hz⟩
      · exact Or.inr ⟨fun z _ hz=>hN z hz,he⟩

theorem ng_delta_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s ngDeltaFormula↔NgDeltaBounded M (n 0) (s 1) (s 0) := by
  -- Separate the three old-language bounded subformulas by capture-free
  -- substitution; no large search across the entire closed sentence.
  have hG:Eval M n s (ngGraphF (free 0) 1 0)↔NgGraph M (n 0) (s 1) := by
    change Eval M n (fun _=>s 1) ngGraphFormula↔_
    exact ng_graph_sem M n _
  have hR:Eval M n s (seqReadF zero zero 0 0)↔SeqRead M (s 0) M.zero M.zero := by
    change Eval M (fun _=>M.zero) s seqFormula↔_
    exact seq_formula_sem M _ _
  have hStep (t : M.Num) : Eval M (push t n) s (ngStepF (fun d=>.var d) 1 0 0)↔
      ∃ u v,M.le u (M.length (s 0))∧M.le v (M.length (s 0))∧
        SeqRead M (s 0) t u∧SeqRead M (s 0) (suc M t) v∧nBit M (s 1) u v :=
    ng_step_sem M (push t n) s
  change ((¬Eval M n s (ngGraphF (free 0) 1 0)→M.length (s 0)=M.zero)∧
    (Eval M n s (ngGraphF (free 0) 1 0)→Eval M n s (seqReadF zero zero 0 0)∧
      ∀ t,M.le t (n 0)→strict M t (n 0)→Eval M (push t n) s (ngStepF (fun d=>.var d) 1 0 0)))↔_
  simp only [hG,hR,hStep,NgDeltaBounded]
  constructor
  · intro h
    refine ⟨h.1,fun g=>⟨(h.2 g).1,?_⟩⟩
    intro t ht
    exact (h.2 g).2 t ht.1 ht
  · intro h
    refine ⟨h.1,fun g=>⟨(h.2 g).1,?_⟩⟩
    intro t _ ht
    exact (h.2 g).2 t ht

theorem ng_singlepath_sem_bounded (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s ngSinglePATHFormula↔
    ∀ a E,∃ P : M.Str,M.le (M.length P) (ngPair M a a)∧NgDeltaBounded M a E P := by
  change (∀ a : M.Num,∀ E : M.Str,∃ P : M.Str,M.le (M.length P) (ngPair M a a)∧
    Eval M (push a n) (push P (push E s)) ngDeltaFormula)↔_
  simp only [ng_delta_sem,push]

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem ng_delta_bounded_iff (a : M.Num) (E P : M.Str) :
    NgDeltaBounded M a E P↔NgDelta M a E P := by
  constructor
  · intro H
    refine ⟨H.1,?_⟩
    intro hG
    obtain ⟨h0,hS⟩:=H.2 hG
    refine ⟨h0,?_⟩
    intro t ht
    obtain ⟨u,v,_,_,hU,hV,hE⟩:=hS t ht
    exact ⟨u,v,hU,hV,hE⟩
  · intro H
    refine ⟨H.1,?_⟩
    intro hG
    obtain ⟨h0,hS⟩:=H.2 hG
    refine ⟨h0,?_⟩
    intro t ht
    obtain ⟨u,v,hU,hV,hE⟩:=hS t ht
    exact ⟨u,v,seq_read_bound F B S hU,seq_read_bound F B S hV,hU,hV,hE⟩

theorem ng_singlepath_sem (n : NEnv M) (s : SEnv M) :
    Holds M n s ngSinglePATHFormula↔NgSinglePATH M := by
  rw [ng_singlepath_sem_bounded]
  unfold NgSinglePATH
  simp only [ng_delta_bounded_iff F B S]

theorem onehot_singlepath_to_ng (P : SinglePath M) : NgSinglePATH M := by
  classical
  intro a E
  by_cases hG:NgGraph M a E
  · by_cases h0:a=M.zero
    · subst a
      obtain ⟨Z,hZ⟩:=empty_string_exists F B S
      refine ⟨Z,by rw [hZ];exact F.B9 _,⟨fun _=>hZ,fun _=>⟨empty_seq_zero F B S Z hZ _,?_⟩⟩⟩
      intro t ht
      exact False.elim (ht.2 (F.B7 _ _ ht.1 (F.B9 _)))
    · have ha:strict M M.zero a := ⟨F.B9 _,Ne.symm h0⟩
      obtain ⟨R,hR,hEq⟩:=ng_graph_to_rect F B S a E ha hG
      obtain ⟨H,hH⟩:=P a R hR
      obtain ⟨Z,hZ,hRead⟩:=rows_to_nguyen_sequence F B S a H hH.2.2.1
      refine ⟨Z,hZ,⟨fun h=>False.elim (h hG),?_⟩⟩
      intro _
      refine ⟨(hRead M.zero M.zero (F.B9 _) ha).mpr hH.2.1,?_⟩
      intro t ht
      obtain ⟨u,hu,hU,_⟩:=hH.2.2.1 t ht.1
      have hnext:=suc_le_of_strict F _ _ ht
      obtain ⟨v,hv,hV,_⟩:=hH.2.2.1 _ hnext
      have hE:row M a u v R := (hH.2.2.2 t ht u hu v hv hU hV).2 (fun H=>H)
      exact ⟨u,v,(hRead _ _ ht.1 hu).mpr hU,(hRead _ _ hnext hv).mpr hV,(hEq _ _ hu hv).mp hE⟩
  · obtain ⟨Z,hZ⟩:=empty_string_exists F B S
    exact ⟨Z,by rw [hZ];exact F.B9 _,⟨fun _=>hZ,fun H=>False.elim (hG H)⟩⟩

theorem ng_singlepath_to_onehot (P : NgSinglePATH M) : SinglePath M := by
  intro a R hR
  obtain ⟨E,hE,hEq⟩:=func_graph_to_ng F B S a R hR
  obtain ⟨Z,hZ,hD⟩:=P a E
  obtain ⟨h0,hStep⟩:=hD.2 hE
  have hRead : ∀ i,M.le i a→∃ r,strict M r a∧SeqRead M Z i r := by
    intro i hi
    by_cases he:i=a
    · subst i
      obtain ⟨j,hj,hj'⟩:=F.B12 a (Ne.symm hR.1.2)
      have hjLt:strict M j a := ⟨hj,fun he=>neq_suc_self F j (he.trans hj'.symm)⟩
      obtain ⟨u,v,hU,hV,hB⟩:=hStep j hjLt
      rw [hj'] at hV
      exact ⟨v,((hEq _ _).mp hB).2.1,hV⟩
    · obtain ⟨u,v,hU,hV,hB⟩:=hStep i ⟨hi,he⟩
      exact ⟨u,((hEq _ _).mp hB).1,hU⟩
  obtain ⟨H,hL,hOH,hRows⟩:=nguyen_sequence_to_rows F B S a Z hRead
  refine ⟨H,hL,(hRows _ _ (F.B9 _) hR.1).mpr h0,hOH,?_⟩
  intro t ht u hu v hv hU hV
  obtain ⟨u',v',hU',hV',hB⟩:=hStep t ht
  have hu' := seq_read_unique F B S ((hRows _ _ ht.1 hu).mp hU) hU'
  have hv' := seq_read_unique F B S ((hRows _ _ (suc_le_of_strict F _ _ ht) hv).mp hV) hV'
  rw [←hu',←hv'] at hB
  exact ⟨False.elim,fun _=>((hEq _ _).mp hB).2.2⟩

omit F B S in
theorem literal_nguyen_iff_onehot (M : Model) (B : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : Holds M n s ngSinglePATHFormula↔Holds M n s SinglePathFormula := by
  let F:=basic_facts M B s
  rw [ng_singlepath_sem F B s,singlepath_sem]
  exact ⟨ng_singlepath_to_onehot F B s,onehot_singlepath_to_ng F B s⟩

#print axioms ng_step_sem
#print axioms ng_delta_sem
#print axioms ng_singlepath_sem_bounded
#print axioms ng_delta_bounded_iff
#print axioms ng_singlepath_sem
#print axioms onehot_singlepath_to_ng
#print axioms ng_singlepath_to_onehot
#print axioms literal_nguyen_iff_onehot
end
end PaperI.RelDFA
