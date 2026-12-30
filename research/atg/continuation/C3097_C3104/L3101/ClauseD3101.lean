import RawLiteralD3101
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

include P in
theorem rawTokenUnique3101(F N t c d:A.α)(hc:GlobalRawCode M F N t c)(hd:GlobalRawCode M F N t d):c=d:=by
  have hc5:leP A c (num M 5):=by rw [←numNV3085 A P];exact hc.2.1
  have hd5:leP A d (num M 5):=by rw [←numNV3085 A P];exact hd.2.1
  obtain ⟨i,hi,ei⟩:=finiteIndex2973 A P c 5 hc5
  obtain ⟨j,hj,ej⟩:=finiteIndex2973 A P d 5 hd5
  rw [ei,←numNV3085 A P i] at hc
  rw [ej,←numNV3085 A P j] at hd
  obtain ⟨_,a0,a1,a2⟩:=rawTokenPhysical3085 A P F N t i hc
  obtain ⟨_,b0,b1,b2⟩:=rawTokenPhysical3085 A P F N t j hd
  have e0:=a0.symm.trans b0
  have e1:=a1.symm.trans b1
  have e2:=a2.symm.trans b2
  have he:i=j:=by omega
  exact ei.trans ((congrArg (num M) he).trans ej.symm)

-- Free [start,L,N,F]. Original BlockOK reduces to totality of token
-- recognition on the window; actual raw token codes are unique and
-- the window has no code outside its interval.
def clauseBlockD3101:DFormula:=
  dallBelow (.var 1) (.ex (windowApp3101 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
def clauseEnv3101(start L N F:A.α):A.Env:=
  Arithmetic.push start (Arithmetic.push L (Arithmetic.push N (fun _=>F)))
include P in
theorem clauseBlockExact3101(start L N F:A.α):
    feval E (clauseEnv3101 A start L N F) clauseBlockD3101↔
      BlockOK M A.zero L (RawWindowCode M (GlobalRawCode M F N) start L):=by
  unfold clauseBlockD3101 BlockOK
  rw [Arithmetic.dallBelow_eval E H]
  change (∀j,ltP A j L→∃c,feval E (Arithmetic.push c (Arithmetic.push j (clauseEnv3101 A start L N F))) (windowApp3101 _ _ _ _ _ _))↔_
  simp only [windowAppExact3101 A P]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro j c hj
      refine ⟨zero_le A C _,?_⟩
      change strict M j (A.add A.zero L)
      rw [zero_add A C]
      exact hj.1
    · intro j _ hj
      change strict M j (A.add A.zero L) at hj
      rw [zero_add A C] at hj
      exact h j ((strictPA3085 A P _ _).mp hj)
    · intro j c d hc hd
      exact rawTokenUnique3101 A P F N (A.add start j) c d hc.2 hd.2
  · intro h j hj
    refine h.2.1 j (zero_le A C _) ?_
    change strict M j (A.add A.zero L)
    rw [zero_add A C]
    exact (strictPA3085 A P _ _).mpr hj

-- Inside clause endpoint scope [endp,start,L,N,F], universal j,c
-- followed by existential literal owner i,a,p.
def clauseCoverageD3101:DFormula:=
  .all (.all (.imp (windowApp3101 (.var 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6))
    (dor (dand (eqNum3101 (.var 1) 0) (eqNum3101 (.var 0) 0))
      (dor (dand (.eq (.var 1) (.var 2)) (eqNum3101 (.var 0) 1))
        (.ex (.ex (.ex (dand (literalApp3101 (.var 0) (.var 1) (.var 2) (.var 6) (.var 7) (.var 8) (.var 9))
          (dand (dlt .zero (.var 2)) (dand (dle (.var 2) (.var 4))
            (dand (dle (.var 4) (.add (.var 2) (.add (.var 1) (nTerm3101 2))))
              (dlt (.add (.var 2) (.add (.var 1) (nTerm3101 2))) (.var 5)))))))))))))
include P in
theorem clauseCoverageExact3101(ep start L N F:A.α):
    feval E (Arithmetic.push ep (clauseEnv3101 A start L N F)) clauseCoverageD3101↔
      ∀j c,RawWindowCode M (GlobalRawCode M F N) start L j c→
      (j=A.zero∧c=A.zero)∨(j=ep∧c=oneA A)∨
        ∃i a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a p∧
          strict M A.zero i∧(M).le i j∧(M).le j (A.add i (A.add a (nv M 2)))∧strict M (A.add i (A.add a (nv M 2))) ep:=by
  unfold clauseCoverageD3101
  change (∀j c,feval E _ (windowApp3101 _ _ _ _ _ _)→feval E _ (dor _ _))↔_
  simp only [windowAppExact3101 A P,Arithmetic.dor_eval,Arithmetic.dand_eval,eqNumEval3101 A P]
  constructor
  · intro h j c hj
    rcases h j c hj with h0|h1|h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨h1.1,h1.2.trans (zero_add A C _)⟩)
    · obtain ⟨i,a,p,hh⟩:=h2
      rw [Arithmetic.dand_eval,literalAppExact3101 A P,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
        Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H] at hh
      simp only [Arithmetic.teval,nTerm3101] at hh
      rw [show nv M 2=A.succ (A.succ A.zero) from (numNV3085 A P 2).trans (numTwo2965 A P)]
      exact Or.inr (Or.inr ⟨i,a,p,hh.1,(strictPA3085 A P _ _).mpr hh.2.1,hh.2.2.1,hh.2.2.2.1,(strictPA3085 A P _ _).mpr hh.2.2.2.2⟩)
  · intro h j c hj
    rcases h j c hj with h0|h1|⟨i,a,p,hh,hi,hlo,hhi,he⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨h1.1,h1.2.trans (zero_add A C _).symm⟩)
    · refine Or.inr (Or.inr ⟨i,a,p,?_⟩)
      rw [Arithmetic.dand_eval,literalAppExact3101 A P,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
        Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H]
      simp only [Arithmetic.teval,nTerm3101]
      rw [show nv M 2=A.succ (A.succ A.zero) from (numNV3085 A P 2).trans (numTwo2965 A P)] at hhi he
      exact ⟨hh,(strictPA3085 A P _ _).mp hi,hlo,hhi,(strictPA3085 A P _ _).mp he⟩

def clauseD3101:DFormula:=
  dand clauseBlockD3101
    (.ex (dand (.eq (.succ (.var 0)) (.var 2))
      (dand (windowApp3101 .zero .zero (.var 1) (.var 2) (.var 3) (.var 4))
        (dand (windowApp3101 (nTerm3101 1) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
          clauseCoverageD3101))))
include P in
theorem clauseDExact3101(start L N F:A.α):
    feval E (clauseEnv3101 A start L N F) clauseD3101↔
      ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L):=by
  unfold clauseD3101 ClauseGrammarI
  rw [Arithmetic.dand_eval,clauseBlockExact3101 A P]
  apply and_congr Iff.rfl
  change (∃ep,feval E (Arithmetic.push ep (clauseEnv3101 A start L N F)) (dand _ _))↔_
  apply exists_congr;intro ep
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,windowAppExact3101 A P,windowAppExact3101 A P,
    clauseCoverageExact3101 A P,nTermEval3101 A P]
  change (A.succ ep=L∧_)↔(suc M ep=L∧_)
  rw [show suc M ep=A.succ ep from scEq3005 A P ep,show num M 1=oneA A from zero_add A C _]
  rfl

#print axioms rawTokenUnique3101
#print axioms clauseBlockExact3101
#print axioms clauseCoverageExact3101
#print axioms clauseDExact3101
end ATG.PAResearch.L2781
