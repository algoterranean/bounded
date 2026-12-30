import NativeCollection2533
namespace ATG.PAResearch.L2533
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.NativeFormula PaperI.PrefixAcquire
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P

-- Same native first-record and clock predicates, with the clock witness
-- exposed as the free string index 2 (rather than existentially quantified).
def clockWith (v:Bool) : FullFormula :=
  .someN (.someN (.someN (.someN (.someS (.and
    (.bounded (subBound (fun i=>if i=0 then .var 2 else if i=1 then .var 1 else if i=2 then .var 0 else .var 3)
      (fun i=>if i=0 then 2 else if i=1 then 0 else 1) (PaperI.TerminalFormula.firstRecord v)))
    (.bounded (subBound (fun i=>if i=0 then .add (.var 0) (C 2) else if i=1 then .var 3 else .var 4)
      (fun _=>3) clockFormula)))))))

def ExactClock (v:Bool) (a z d W:A.α) : Prop :=
  ∃t q b n:A.α,∃Z:A.α,
    Eval M (terminalNums M q b n t) (terminalStrings M a z Z) (PaperI.TerminalFormula.firstRecord v) ∧
    Eval M (clockNums M n t d) (fun _=>W) clockFormula

theorem clockWith_sem (v:Bool) (n:NEnv M) (s:SEnv M) :
    Holds M n s (clockWith v) ↔ ExactClock A P v (s 1) (s 0) (n 0) (s 2) := by
  unfold clockWith ExactClock
  simp only [Holds,eval_subBound]
  constructor <;> rintro ⟨t,q,b,m,Z,h,hclock⟩ <;> refine ⟨t,q,b,m,Z,?_,?_⟩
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
    have hcn : subNEnv M (push m (push b (push q (push t n)))) (push Z s)
      (fun i=>if i=0 then .add (.var 0) (C 2) else if i=1 then .var 3 else .var 4)=clockNums M m t (n 0) := by
      funext i
      unfold clockNums
      by_cases h0:i=0
      · simp [subNEnv,evalTerm,push,h0,ATGPaperIIIModEntail.evalNatTerm_generic];rfl
      · by_cases h1:i=1 <;> simp [subNEnv,evalTerm,push,h0,h1]
    have hcs : subSEnv M (push Z s) (fun _=>3)=(fun _=>s 2) := by funext i;rfl
    first | simpa [hn,hs] using h | simpa [hcn,hcs] using hclock

def clockTruth : FullFormula :=
  .implies (.bounded markedFormula)
    (.or (.and (clockWith true) ordinaryRawSatFull)
        (.and (clockWith false) (.not ordinaryRawSatFull)))

theorem clockTruth_sem (n:NEnv M) (s:SEnv M) :
    Holds M n s clockTruth ↔ (s 0≠A.zero →
      (ExactClock A P true (s 1) (s 0) (n 0) (s 2) ∧ OrdinarySatI M (s 0))∨
      (ExactClock A P false (s 1) (s 0) (n 0) (s 2) ∧ ¬OrdinarySatI M (s 0))) := by
  unfold clockTruth
  simp only [Holds,actual_marker_sem A P,actual_marked_nonzero A P,clockWith_sem,
    ordinaryRawSatFull_sem]

-- Positive model of literal D therefore contains simultaneous exact native
-- clock witnesses for all nonzero inputs in every internal finite interval.
theorem actual_PA_TDec_clock_rosters (ρ:A.Env) (h:feval A ρ PA_TDec) :
    ∃a d:A.α,leP A (oneA A) d ∧ ValidDecCodeI M a ∧
      ∀N:A.α,∃ r s,∀z,ltP A z N→z≠A.zero →
        (ExactClock A P true a z d (beta E r s z) ∧ OrdinarySatI M z)∨
        (ExactClock A P false a z d (beta E r s z) ∧ ¬OrdinarySatI M z) := by
  obtain ⟨a,d,hd,ha,hD⟩:=(actual_named_PA_nonzero A P ρ).mp h
  refine ⟨a,d,hd,ha,?_⟩
  intro N
  let ρ' : A.Env := fun i=>if i=0 then a else d
  let ns : TS := fun _=>.var 3
  let ss : TS := fun i=>if i=0 then .var 1 else if i=1 then .var 2 else .var 0
  have htot : ∀i,ltP A i N→∃w,Holds M
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ')) ns)
      (Arithmetic.envT A (Arithmetic.push w (Arithmetic.push i ρ')) ss) clockTruth := by
    intro i _
    by_cases hi:i=A.zero
    · refine ⟨A.zero,(clockTruth_sem A P _ _).mpr (fun hn=>False.elim (hn hi))⟩
    · rcases hD i hi with ⟨⟨t,q,b,n,Z,W,hrec,hclock⟩,hsat⟩|⟨⟨t,q,b,n,Z,W,hrec,hclock⟩,huns⟩
      · refine ⟨W,(clockTruth_sem A P _ _).mpr (fun _=>Or.inl ⟨⟨t,q,b,n,Z,hrec,hclock⟩,hsat⟩)⟩
      · refine ⟨W,(clockTruth_sem A P _ _).mpr (fun _=>Or.inr ⟨⟨t,q,b,n,Z,hrec,hclock⟩,huns⟩)⟩
  obtain ⟨r,s,h⟩:=actual_native_collect A P clockTruth ns ss ρ' N htot
  exact ⟨r,s,fun z hz hn=>(clockTruth_sem A P _ _).mp (h z hz) hn⟩

#print axioms clockWith_sem
#print axioms clockTruth_sem
#print axioms actual_PA_TDec_clock_rosters
end ATG.PAResearch.L2533
