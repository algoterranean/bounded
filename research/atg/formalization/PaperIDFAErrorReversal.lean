import PaperIDFAProductCorrect
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 4000000

def WL (M : Model) (bounded : Bool) : Prop := ∀ m s D0 D1 A,Valid M m s D0 D1 A→
  ∃ L Y H,M.le (M.length Y) L∧(bounded=true→M.le L (M.add m m))∧
    RunI M m s L D0 D1 H (fun i=>M.bit i Y)∧¬(Accept M m L A H↔EqLang M L Y)

def eqLangFull : FullFormula := .bounded
  ((existsN (free 0) fun a=>NativeFormula.and (blockF (free 0) a 1)
    (eq (free 0) (add a a))) 0)

def rawErrorAccept : FullFormula := .bounded (subBound
  (fun i=>if i=0 then .var 2 else .var 0)
  (fun i=>if i=0 then 2 else 0) acceptFormula)

def rawErrorCorrect : FullFormula :=
  .and (.implies rawErrorAccept eqLangFull) (.implies eqLangFull rawErrorAccept)

def rawLengthGuard (bounded : Bool) : FullFormula := .and (.bounded (.le (.length 0) (.var 0)))
  (if bounded then .bounded (.le (.var 0) (.add (.var 2) (.var 2))) else .bounded .truth)

def WLFormula (bounded : Bool) : FullFormula :=
  .allN (.allN (.allS (.allS (.allS (.implies promiseValid (.someN (.someS
    (.and (rawLengthGuard bounded) (.someS (.and rawChecked (.not rawErrorCorrect)))))))))))

theorem eq_lang_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s eqLangFull↔EqLang M (n 0) (s 1) := by
  simp only [eqLangFull,Holds,EqLang,Block,blockF,NativeFormula.and,NativeFormula.iff,
    existsN,all,imp,free,lt,le,eq,bit,add,Eval,evalTerm,push,strict]
  constructor
  · rintro ⟨a,ha,hA,he⟩
    exact ⟨a,⟨hA.1,fun i hi=>⟨(hA.2 i hi.1 hi).1,(hA.2 i hi.1 hi).2⟩⟩,he⟩
  · rintro ⟨a,⟨ha,hA⟩,he⟩
    exact ⟨a,ha,⟨ha,fun i _ hi=>⟨(hA i hi).mp,(hA i hi).mpr⟩⟩,he⟩

theorem raw_error_accept_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s rawErrorAccept↔Accept M (n 2) (n 0) (s 2) (s 0) := by
  simp only [rawErrorAccept,Holds,eval_subBound,accept_sem]
  rfl

theorem raw_error_correct_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s rawErrorCorrect↔(Accept M (n 2) (n 0) (s 2) (s 0)↔EqLang M (n 0) (s 1)) := by
  simp only [rawErrorCorrect,Holds,raw_error_accept_sem,eq_lang_sem]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem raw_length_guard_sem (M : Model) (n : NEnv M) (s : SEnv M) (b : Bool) :
    Holds M n s (rawLengthGuard b)↔M.le (M.length (s 0)) (n 0)∧
      (b=true→M.le (n 0) (M.add (n 2) (n 2))) := by
  cases b <;> simp [rawLengthGuard,Holds,Eval,evalTerm]

theorem wl_sentence_sem (M : Model) (n : NEnv M) (s : SEnv M) (b : Bool) :
    Holds M n s (WLFormula b)↔WL M b := by
  simp only [WLFormula,Holds,promiseValid_sem,raw_length_guard_sem,rawChecked_sem,raw_error_correct_sem,push,WL]
  grind

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem wl_implies_run (b : Bool) (W : WL M b) : RUN M := by
  intro m s D0 D1 A hv h X hX
  obtain ⟨E0,E1,Q,hV,hE0,hE1,hQ⟩:=product_dfa F B S (h:=h) (X:=X) hv
  obtain ⟨L,Y,K,hY,_,hK,hErr⟩:=W _ _ E0 E1 Q hV
  have hE : EdgeCodes M m h D0 D1 X E0 E1 := ⟨hE0,hE1⟩
  have hhL : M.le h L := by
    rcases F.B10 h L with H|H
    · exact H
    · exact False.elim (hErr (product_short_correct F B S hv hE hK hQ H))
  exact product_extract F B S hv hE hK hhL

theorem promise_raw_word (a b : M.Num) :
    ∃ Y : M.Str,M.le (M.length Y) (M.add a b)∧Block M (fun i=>M.bit i Y) (M.add a b) a := by
  obtain ⟨Y,hY,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B (.le (.var 1) (.var 0))
    (fun _=>a) S (M.add a b)
  exact ⟨Y,hY,F.B8 _ _,fun i hi=>hBits i hi⟩

theorem promise_eq_lang {a b : M.Num} {Y : M.Str}
    (H : Block M (fun i=>M.bit i Y) (M.add a b) a) :
    EqLang M (M.add a b) Y↔a=b := by
  constructor
  · rintro ⟨c,hC,he⟩
    have h:=block_unique F B S H hC
    subst c
    exact (add_cancel_left F B S _ _ _ he).symm
  · intro he
    exact ⟨a,H,by rw [←he]⟩

theorem wfin_implies_wl (W : WFin M) (b : Bool) : WL M b := by
  intro m s D0 D1 A hv
  obtain ⟨a,c,H,ha,hc,hH,hErr⟩:=W m s D0 D1 A hv
  obtain ⟨Y,hY,hB⟩:=promise_raw_word F B S a c
  have hLen : M.le (M.add a c) (M.add m m) :=
    le_trans F B S _ _ _ (add_le_add_right F B S _ _ _ ha) (add_le_add_left F B S _ _ _ hc)
  refine ⟨M.add a c,Y,H,hY,fun _=>hLen,⟨hH.1,hH.2.1,hH.2.2.1,?_⟩,?_⟩
  · intro t ht u hu v hv' hU hV
    have hT:=hH.2.2.2 t ht u hu v hv' hU hV
    have hh:=hB.2 t ht
    exact ⟨fun hx=>hT.1 (hh.mp hx),fun hx=>hT.2 (fun h=>hx (hh.mpr h))⟩
  · intro he
    exact hErr (he.trans (promise_eq_lang F B S hB))

theorem wfin_implies_run (W : WFin M) : RUN M :=
  wl_implies_run F B S true (wfin_implies_wl F B S W true)

theorem literal_error_implies_run (M : Model) (B : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) (b : Bool) :
    Holds M n s (WLFormula b)→Holds M n s RUNFormula := by
  rw [wl_sentence_sem,run_sentence_sem]
  exact wl_implies_run (basic_facts M B s) B s b

#print axioms eq_lang_sem
#print axioms raw_error_accept_sem
#print axioms raw_error_correct_sem
#print axioms raw_length_guard_sem
#print axioms wl_sentence_sem
#print axioms wl_implies_run
#print axioms promise_raw_word
#print axioms promise_eq_lang
#print axioms wfin_implies_wl
#print axioms wfin_implies_run
#print axioms literal_error_implies_run
end
end PaperI.RelDFA
