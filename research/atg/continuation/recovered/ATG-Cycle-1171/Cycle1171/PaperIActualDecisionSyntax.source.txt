import PaperIPrefixGeneric
import PaperITerminalAmbient
/-! Literal old-language clock-free and clock-certified decision sentences,
with actual raw formula grammar, raw SAT verifier and native terminal records. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PaperI.ActualDecisionSyntax
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.PrefixGeneric
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical

def rawValidCNFFormula : Formula :=
  (existsN (len 0) fun Nn=>conj (eq (len 0) (succ (times (N 3) Nn)))
    (conj (bit (times (N 3) Nn) 0) (grammarP Nn))) 0

def RawValidI (M : Model) (V : M.Str) : Prop :=
  ∃ Nn,M.length V=suc M (M.mul (nv M 3) Nn)∧M.bit (M.mul (nv M 3) Nn) V∧
    GlobalRawGrammar M (GlobalRawCode M V Nn) Nn

theorem rawValidCNFFormula_semI (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Eval M n s rawValidCNFFormula↔RawValidI M (s 0) := by
  let F:=basic_facts M H s
  simp only [rawValidCNFFormula,RawValidI,eval_ex,eval_conj,eval_eqE,eval_bitE,grammarP_semI F H s,mval_lenI,
    mval_times,mval_N,mval_succ,val_boundVar]
  constructor
  · rintro ⟨Nn,_,h⟩;exact ⟨Nn,h⟩
  · rintro ⟨Nn,hlen,hmark,hg⟩
    have hN : M.le Nn (M.length (s 0)) := by
      rw [hlen]
      have h3 : M.le M.one (nv M 3) := by rw [←nv_one F H s];exact nv_le F 1 3 (by decide)
      have hmul:=mul_mono F H s M.one (nv M 3) Nn h3
      rw [mul_comm F H s M.one Nn,mul_oneI F H s] at hmul
      exact le_trans F H s _ _ _ hmul (le_suc F _ _ (le_refl F _))
    exact ⟨Nn,hN,hlen,hmark,hg⟩

theorem emitted_raw_validI {M : Model} (H : Satisfies M V0.Axiom) (s : SEnv M)
    (W B : M.Num) (d : Nat) (e : Tree M) (Z V : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z)
    (hV : M.length V=suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M (rowsI M B d) (commonLen M (commonU M W B d))))→
       (M.bit j V↔MEmitBit M (commonD M (commonU M W B d)) (rowsI M B d) (commonLen M (commonU M W B d)) j Z)) :
    RawValidI M V := by
  let F:=basic_facts M H s
  exact ⟨MTokenCount M (rowsI M B d) (commonLen M (commonU M W B d)),hV,F.L2 _ _ hV.symm,
    emitted_global_grammarI F H s W B d e Z V hw hz hbits⟩

def markedFormula : Formula :=
  (existsN (len 0) fun n=>conj (eq (len 0) (succ n)) (bit n 0)) 0

def MarkedI (M : Model) (F : M.Str) : Prop := ∃ n,M.length F=suc M n∧M.bit n F

theorem markedFormula_semI (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Eval M n s markedFormula↔MarkedI M (s 0) := by
  let F:=basic_facts M H s
  simp only [markedFormula,MarkedI,eval_ex,eval_conj,eval_eqE,eval_bitE,mval_lenI,mval_succ,val_boundVar]
  exact ⟨fun ⟨i,_,he,hb⟩=>⟨i,he,hb⟩,fun ⟨i,he,hb⟩=>⟨i,by change M.le i (M.length (s 0));rw [he];exact le_suc F _ _ (le_refl F _),he,hb⟩⟩

def RawSatI (M : Model) (V : M.Str) : Prop :=
  ∃ A : M.Str,Eval M (fun _=>M.zero) (rawInputs M V A) actualRawVerifierFormula

def rawSatFull : FullFormula :=
  .someS (.bounded (subBound (fun _=>.zero) (fun i=>if i=0 then 1 else 0) actualRawVerifierFormula))

theorem rawSatFull_semI (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s rawSatFull↔RawSatI M (s 0) := by
  unfold rawSatFull RawSatI
  simp only [Holds,eval_subBound]
  constructor <;> rintro ⟨A,h⟩ <;> refine ⟨A,?_⟩
  all_goals
    have he : subSEnv M (push A s) (fun i=>if i=0 then 1 else 0)=rawInputs M (s 0) A := by
      funext i;by_cases hi : i=0 <;> simp [subSEnv,Function.comp_def,rawInputs,push,hi]
    simpa [subNEnv,evalTerm,he] using h

def ValidDecCodeI (M : Model) (A : M.Str) : Prop :=
  ∃ q b : M.Num, ∃ R : M.Str,
    Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then A else R) (PaperI.RankFormula.staticFormula .decision)

def validDecCodeFull : FullFormula :=
  .someN (.someN (.someS (.bounded
    (subBound (fun i=>if i=0 then .var 1 else .var 0) (fun i=>if i=0 then 1 else 0)
      (PaperI.RankFormula.staticFormula .decision)))))

theorem validDecCodeFull_semI (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s validDecCodeFull↔ValidDecCodeI M (s 0) := by
  unfold validDecCodeFull ValidDecCodeI
  simp only [Holds,eval_subBound]
  constructor <;> rintro ⟨q,b,R,h⟩ <;> refine ⟨q,b,R,?_⟩
  all_goals
    have hn : subNEnv M (push b (push q n)) (push R s) (fun i=>if i=0 then .var 1 else .var 0)=
        (fun i=>if i=0 then q else b) := by
      funext i;by_cases hi : i=0 <;> simp [subNEnv,evalTerm,push,hi]
    have hs : subSEnv M (push R s) (fun i=>if i=0 then 1 else 0)=(fun i=>if i=0 then s 0 else R) := by
      funext i;by_cases hi : i=0 <;> simp [subSEnv,Function.comp_def,push,hi]
    simpa [hn,hs] using h

def terminalNums (M : Model) (q b n t : M.Num) : NEnv M :=
  fun i=>if i=0 then q else if i=1 then b else if i=2 then n else t
def terminalStrings (M : Model) (A V Z : M.Str) : SEnv M :=
  fun i=>if i=0 then A else if i=1 then Z else V

def TerminalI (M : Model) (v : Bool) (A V : M.Str) : Prop :=
  ∃ t q b n : M.Num, ∃ Z : M.Str,Eval M (terminalNums M q b n t) (terminalStrings M A V Z) (PaperI.TerminalFormula.firstRecord v)

/-- Context strings 0=input, 1=code; bind t,q,b,n and actual Z. -/
def terminalFull (v : Bool) : FullFormula :=
  .someN (.someN (.someN (.someN (.someS (.bounded
    (subBound (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)
      (fun i=>if i=0 then 2 else if i=1 then 0 else 1)
      (PaperI.TerminalFormula.firstRecord v)))))))

theorem terminalFull_semI (M : Model) (n : NEnv M) (s : SEnv M) (v : Bool) :
    Holds M n s (terminalFull v)↔TerminalI M v (s 1) (s 0) := by
  unfold terminalFull TerminalI
  simp only [Holds,eval_subBound]
  constructor <;> rintro ⟨t,q,b,m,Z,h⟩ <;> refine ⟨t,q,b,m,Z,?_⟩
  all_goals
    have hn : subNEnv M (push m (push b (push q (push t n)))) (push Z s)
      (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)=terminalNums M q b m t := by
      funext i
      unfold terminalNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0]
      · by_cases h1:i=1
        · simp [subNEnv,evalTerm,push,h0,h1]
        · by_cases h2:i=2 <;> simp [subNEnv,evalTerm,push,h0,h1,h2]
    have hs : subSEnv M (push Z s) (fun i=>if i=0 then 2 else if i=1 then 0 else 1)=terminalStrings M (s 1) (s 0) Z := by
      funext i;unfold terminalStrings
      by_cases h0:i=0
      · simp [subSEnv,Function.comp_def,push,h0]
      · by_cases h1:i=1 <;> simp [subSEnv,Function.comp_def,push,h0,h1]
    simpa [hn,hs] using h

def UDecI (M : Model) : Prop :=
  ∃ A : M.Str,ValidDecCodeI M A∧
    ∀ V : M.Str,RawValidI M V→
      (TerminalI M true A V∧RawSatI M V)∨(TerminalI M false A V∧¬RawSatI M V)

def UDecFormula : FullFormula :=
  .someS (.and validDecCodeFull
    (.allS (.implies (.bounded rawValidCNFFormula)
      (.or (.and (terminalFull true) rawSatFull)
        (.and (terminalFull false) (.not rawSatFull))))))

theorem UDecFormula_semI (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Holds M n s UDecFormula↔UDecI M := by
  unfold UDecFormula UDecI
  simp only [Holds,validDecCodeFull_semI,rawValidCNFFormula_semI M H,terminalFull_semI,rawSatFull_semI,push]

theorem rawSat_numericI (M : Model) (V : M.Str) (n : NEnv M) :
    RawSatI M V↔∃ A : M.Str,Eval M n (rawInputs M V A) actualRawVerifierFormula := by
  unfold RawSatI
  have he : ∀ A : M.Str,Eval M (fun _=>M.zero) (rawInputs M V A) actualRawVerifierFormula↔
      Eval M n (rawInputs M V A) actualRawVerifierFormula := by
    intro A
    apply formula_local (M:=M) actualRawVerifierFormula actualRawVerifier_scoped
    · intro i hi;omega
    · intro i hi;rfl
  exact exists_congr he

theorem terminalI_verdictI (M : Model) (v : Bool) (A V : M.Str) :
    TerminalI M v A V↔PaperI.TerminalAmbient.Verdict M A V v := by
  unfold TerminalI PaperI.TerminalAmbient.Verdict PaperI.TerminalAmbient.Record
  constructor
  · rintro ⟨t,q,b,n,Z,h⟩;exact ⟨q,b,n,t,Z,h⟩
  · rintro ⟨q,b,n,t,Z,h⟩;exact ⟨t,q,b,n,Z,h⟩

theorem UDecI_implies_verdict (M : Model) (h : UDecI M) :
    ∃ A : M.Str,∀ V : M.Str,RawValidI M V→
      ∃ v : Bool,PaperI.TerminalAmbient.Verdict M A V v∧(v=true↔RawSatI M V) := by
  obtain ⟨A,hV,h⟩:=h
  refine ⟨A,?_⟩
  intro V hv
  rcases h V hv with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact ⟨true,(terminalI_verdictI M true A V).mp ht,by simp [hs]⟩
  · exact ⟨false,(terminalI_verdictI M false A V).mp ht,by simp [hs]⟩

theorem rawValid_markedI (M : Model) (V : M.Str) (h : RawValidI M V) : MarkedI M V := by
  obtain ⟨N,hlen,hbit,_⟩:=h
  exact ⟨M.mul (nv M 3) N,hlen,hbit⟩

def clockNums (M : Model) (n t d : M.Num) : NEnv M :=
  fun i=>if i=0 then M.add n (nv M 2) else if i=1 then t else d

def ClockedTerminalI (M : Model) (v : Bool) (A V : M.Str) (d : M.Num) : Prop :=
  ∃ t q b n : M.Num,∃ Z W : M.Str,
    Eval M (terminalNums M q b n t) (terminalStrings M A V Z) (PaperI.TerminalFormula.firstRecord v)∧
    Eval M (clockNums M n t d) (fun _=>W) clockFormula

/-- Context number 0=degree; strings 0=input,1=code. Bind actual
t,q,b,n and both marked terminal/clock witnesses. The degree is
an ordinary model number, not an externally fixed numeral. -/
def clockedTerminalFull (v : Bool) : FullFormula :=
  .someN (.someN (.someN (.someN (.someS (.someS (.and
    (.bounded (subBound (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)
      (fun i=>if i=0 then 3 else if i=1 then 1 else 2)
      (PaperI.TerminalFormula.firstRecord v)))
    (.bounded (subBound (fun i=>if i=0 then .add (.var 0) (C 2) else if i=1 then .var 3 else .var 4)
      (fun _=>0) clockFormula))))))))

theorem clockedTerminalFull_semI (M : Model) (n : NEnv M) (s : SEnv M) (v : Bool) :
    Holds M n s (clockedTerminalFull v)↔ClockedTerminalI M v (s 1) (s 0) (n 0) := by
  unfold clockedTerminalFull ClockedTerminalI
  simp only [Holds,eval_subBound]
  constructor <;> rintro ⟨t,q,b,m,Z,W,h,hclock⟩ <;> refine ⟨t,q,b,m,Z,W,?_,?_⟩
  all_goals
    have hn : subNEnv M (push m (push b (push q (push t n)))) (push W (push Z s))
      (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)=terminalNums M q b m t := by
      funext i
      unfold terminalNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0]
      · by_cases h1:i=1
        · simp [subNEnv,evalTerm,push,h0,h1]
        · by_cases h2:i=2 <;> simp [subNEnv,evalTerm,push,h0,h1,h2]
    have hs : subSEnv M (push W (push Z s)) (fun i=>if i=0 then 3 else if i=1 then 1 else 2)=terminalStrings M (s 1) (s 0) Z := by
      funext i;unfold terminalStrings
      by_cases h0:i=0
      · simp [subSEnv,Function.comp_def,push,h0]
      · by_cases h1:i=1 <;> simp [subSEnv,Function.comp_def,push,h0,h1]
    have hcn : subNEnv M (push m (push b (push q (push t n)))) (push W (push Z s))
      (fun i=>if i=0 then .add (.var 0) (C 2) else if i=1 then .var 3 else .var 4)=clockNums M m t (n 0) := by
      funext i
      unfold clockNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0,ATGPaperIIIModEntail.evalNatTerm_generic];rfl
      · by_cases h1:i=1 <;> simp [subNEnv,evalTerm,push,h0,h1]
    have hcs : subSEnv M (push W (push Z s)) (fun _=>0)=(fun _=>W) := by funext i;rfl
    first | simpa [hn,hs] using h | simpa [hcn,hcs] using hclock

def TDecI (M : Model) : Prop :=
  ∃ A : M.Str,∃ d : M.Num,M.le M.one d∧ValidDecCodeI M A∧
    ∀ V : M.Str,MarkedI M V→
      (ClockedTerminalI M true A V d∧RawSatI M V)∨(ClockedTerminalI M false A V d∧¬RawSatI M V)

def TDecFormula : FullFormula :=
  .someS (.someN (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
    (.allS (.implies (.bounded markedFormula)
      (.or (.and (clockedTerminalFull true) rawSatFull)
        (.and (clockedTerminalFull false) (.not rawSatFull))))))))

theorem TDecFormula_semI (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Holds M n s TDecFormula↔TDecI M := by
  unfold TDecFormula TDecI
  simp only [Holds,validDecCodeFull_semI,markedFormula_semI M H,clockedTerminalFull_semI,rawSatFull_semI,push,Eval,evalTerm]

theorem clockedTerminal_forgetI (M : Model) (v : Bool) (A V : M.Str) (d : M.Num) :
    ClockedTerminalI M v A V d→TerminalI M v A V := by
  rintro ⟨t,q,b,n,Z,W,h,hclock⟩;exact ⟨t,q,b,n,Z,h⟩

theorem TDecI_implies_UDecI (M : Model) : TDecI M→UDecI M := by
  rintro ⟨A,d,hd,hvalid,h⟩
  refine ⟨A,hvalid,?_⟩
  intro V hV
  rcases h V (rawValid_markedI M V hV) with ⟨ht,hs⟩|⟨ht,hs⟩
  · exact Or.inl ⟨clockedTerminal_forgetI M true A V d ht,hs⟩
  · exact Or.inr ⟨clockedTerminal_forgetI M false A V d ht,hs⟩

theorem TDec_implies_UDec_holds (M : Model) (H : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    Holds M n s TDecFormula→Holds M n s UDecFormula :=
  fun h=>(UDecFormula_semI M H n s).mpr (TDecI_implies_UDecI M ((TDecFormula_semI M H n s).mp h))

/-- The terminal appointment obstruction for one represented valid raw
CNF family refutes the exact literal manuscript UDec and TD sentences.
No abstraction of raw SAT or missing rank/history is introduced. -/
theorem UDec_refute_familyI (M : Model) (H : Satisfies M V0.Axiom)
    (C : M.Num→M.Str) (bound : M.Num)
    (hvalid : ∀ j,M.le j bound→RawValidI M (C j))
    (hnon : ¬∃ E : M.Str,∀ j,M.le j bound→∃ v : Bool,
      PaperI.TerminalAmbient.Verdict M E (C j) v∧
      (v=true↔∃ A : M.Str,Eval M (fun _=>j) (rawInputs M (C j) A) actualRawVerifierFormula))
    (n : NEnv M) (s : SEnv M) : ¬Holds M n s UDecFormula := by
  intro h
  obtain ⟨E,hE⟩:=UDecI_implies_verdict M ((UDecFormula_semI M H n s).mp h)
  apply hnon
  refine ⟨E,?_⟩
  intro j hj
  obtain ⟨v,hv,hs⟩:=hE (C j) (hvalid j hj)
  exact ⟨v,hv,hs.trans (rawSat_numericI M (C j) (fun _=>j))⟩

theorem TDec_refute_familyI (M : Model) (H : Satisfies M V0.Axiom)
    (C : M.Num→M.Str) (bound : M.Num)
    (hvalid : ∀ j,M.le j bound→RawValidI M (C j))
    (hnon : ¬∃ E : M.Str,∀ j,M.le j bound→∃ v : Bool,
      PaperI.TerminalAmbient.Verdict M E (C j) v∧
      (v=true↔∃ A : M.Str,Eval M (fun _=>j) (rawInputs M (C j) A) actualRawVerifierFormula))
    (n : NEnv M) (s : SEnv M) : ¬Holds M n s TDecFormula :=
  fun h=>UDec_refute_familyI M H C bound hvalid hnon n s (TDec_implies_UDec_holds M H n s h)

def fullScopedB (num str : Nat) : FullFormula→Bool
  | .bounded p=>formulaScopedB num str p
  | .falsum|.truth=>true
  | .and p q|.or p q|.implies p q=>fullScopedB num str p && fullScopedB num str q
  | .not p=>fullScopedB num str p
  | .allN p|.someN p=>fullScopedB (num+1) str p
  | .allS p|.someS p=>fullScopedB num (str+1) p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem rawValidCNFFormula_scoped : formulaScoped 0 1 rawValidCNFFormula :=
  (formulaScopedB_exact 0 1 rawValidCNFFormula).mp (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem UDecFormula_closed : fullScopedB 0 0 UDecFormula=true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem TDecFormula_closed : fullScopedB 0 0 TDecFormula=true := by decide

#print axioms rawValidCNFFormula_semI
#print axioms emitted_raw_validI
#print axioms markedFormula_semI
#print axioms rawSatFull_semI
#print axioms validDecCodeFull_semI
#print axioms terminalFull_semI
#print axioms UDecFormula_semI
#print axioms rawSat_numericI
#print axioms terminalI_verdictI
#print axioms UDecI_implies_verdict
#print axioms rawValid_markedI
#print axioms clockedTerminalFull_semI
#print axioms TDecFormula_semI
#print axioms clockedTerminal_forgetI
#print axioms TDecI_implies_UDecI
#print axioms TDec_implies_UDec_holds
#print axioms UDec_refute_familyI
#print axioms TDec_refute_familyI
#print axioms rawValidCNFFormula_scoped
#print axioms UDecFormula_closed
#print axioms TDecFormula_closed
end PaperI.ActualDecisionSyntax
