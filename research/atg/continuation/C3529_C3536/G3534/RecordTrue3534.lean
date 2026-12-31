import CanonicalV03534
import PaperIStandardClocked
import ReceiptMatrix3494

namespace G3510
open G3446 G3494 ATG.TwoSorted ATG.StandardV0
open PaperI.ActualDecisionSyntax PaperI.TerminalFormula PaperI.StandardClocked
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- Literal single old bounded formula compares two arbitrary actual
-- first-terminal histories, using the same E and F but independent
-- headers, horizons and physical trace words.
def recN (o:Nat):Nat→NTerm:=fun i=>if i=0 then .var o else if i=1 then .var (o+1)
  else if i=2 then .var (o+2) else .var (o+3)
def recS (k:Nat):Nat→Nat:=fun i=>if i=0 then 0 else if i=1 then k else 1

def agreeRec (a v:Bool):Formula:=.implies
  (.and (subBound (recN 0) (recS 2) (firstRecord a))
    (subBound (recN 4) (recS 3) (firstRecord v)))
  (if a=v then .eq (.var 3) (.var 7) else .falsum)

theorem rec_eval (M:Model)(n:NEnv M)(s:SEnv M)(o k:Nat)(a:Bool):
    Eval M n s (subBound (recN o) (recS k) (firstRecord a))↔
      Eval M (terminalNums M (n o) (n (o+1)) (n (o+2)) (n (o+3)))
        (terminalStrings M (s 0) (s 1) (s k)) (firstRecord a):=by
  rw [eval_subBound]
  have hn:subNEnv M n s (recN o)=terminalNums M (n o) (n (o+1)) (n (o+2)) (n (o+3)):=by
    funext i
    by_cases h0:i=0
    · simp [recN,terminalNums,subNEnv,evalTerm,h0]
    · by_cases h1:i=1
      · simp [recN,terminalNums,subNEnv,evalTerm,h0,h1]
      · by_cases h2:i=2 <;> simp [recN,terminalNums,subNEnv,evalTerm,h0,h1,h2]
  have hs:subSEnv M s (recS k)=terminalStrings M (s 0) (s 1) (s k):=by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [recS,terminalStrings,subSEnv,h0,h1]
  rw [hn,hs]

theorem agreeRec_exact (M:Model)(n:NEnv M)(s:SEnv M)(a v:Bool):
    Eval M n s (agreeRec a v)↔
      (Eval M (terminalNums M (n 0) (n 1) (n 2) (n 3)) (terminalStrings M (s 0) (s 1) (s 2)) (firstRecord a)∧
       Eval M (terminalNums M (n 4) (n 5) (n 6) (n 7)) (terminalStrings M (s 0) (s 1) (s 3)) (firstRecord v)→
       n 3=n 7∧a=v):=by
  simp only [agreeRec,Eval,rec_eval,evalTerm]
  by_cases h:a=v
  · rw [if_pos h]
    change (_→n 3=n 7)↔(_→n 3=n 7∧a=v)
    exact ⟨fun hh hpair=>⟨hh hpair,h⟩,fun hh hpair=>(hh hpair).1⟩
  · rw [if_neg h]
    change (_→False)↔(_→n 3=n 7∧a=v)
    exact ⟨fun hh hpair=>False.elim (hh hpair),fun hh hpair=>h (hh hpair).2⟩

theorem agreeRec_standard (a v:Bool):UniversalTruth stdCanonical (agreeRec a v):=by
  intro n s
  apply (agreeRec_exact _ _ _ a v).mpr
  rintro ⟨ha,hv⟩
  exact standard_firstRecord_functional
    ((std_firstRecord_eval (s 0) (s 1) (s 2) (n 0) (n 1) (n 2) (n 3) a).mp ha)
    ((std_firstRecord_eval (s 0) (s 1) (s 3) (n 4) (n 5) (n 6) (n 7) v).mp hv)

theorem true_open_record_functional {P:Structure}(HU:UOpen P)(H:SmallFacts P)
    (a v:Bool)(E F Z W:(lenModel P H).Str)
    (q b n t q' b' n' t':(lenModel P H).Num)
    (ha:Eval (lenModel P H) (terminalNums (lenModel P H) q b n t)
      (terminalStrings (lenModel P H) E F Z) (firstRecord a))
    (hv:Eval (lenModel P H) (terminalNums (lenModel P H) q' b' n' t')
      (terminalStrings (lenModel P H) E F W) (firstRecord v)):t=t'∧a=v:=by
  let M:=lenModel P H
  let nr:NEnv M:=push q (push b (push n (push t (push q' (push b' (push n' (fun _=>t')))))))
  let sr:SEnv M:=push E (push F (push Z (fun _=>W)))
  have hh:=all_bounded_transfer HU H (agreeRec a v) (agreeRec_standard a v) nr sr
  have h:= (agreeRec_exact M nr sr a v).mp hh
  exact h ⟨ha,hv⟩

theorem true_open_clocked_sign {P:Structure}(HU:UOpen P)(H:SmallFacts P)
    (a v:Bool)(E F:(lenModel P H).Str)(d d':(lenModel P H).Num)
    (ha:ClockedTerminalI (lenModel P H) a E F d)
    (hv:ClockedTerminalI (lenModel P H) v E F d'):a=v:=by
  obtain ⟨t,q,b,n,Z,_,h1,_⟩:=ha
  obtain ⟨t',q',b',n',W,_,h2,_⟩:=hv
  exact (true_open_record_functional HU H a v E F Z W q b n t q' b' n' t' h1 h2).2

#print axioms rec_eval
#print axioms agreeRec_exact
#print axioms agreeRec_standard
#print axioms true_open_record_functional
#print axioms true_open_clocked_sign
end
end G3510
