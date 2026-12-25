import PaperIPumpingNested1076
import PaperIPumpingRepeatWord1075

/-! The exact repeated-variable decomposition, with its actual nested span
coordinates and genuine copied word at every represented repetition count.
Only constructing the new seven-field parse remains a separate obligation. -/
namespace ATG.PaperIPumpingDecomposition1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIICNExponent ATGPaperIIIPureBitLength ATGPaperIIICNBareLaws ATGPaperIIICNBarePow
open ATG.PaperIPumpingNumericCode1074 ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingNested1076 ATG.PaperIPumpingFactor1075
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingRepeatWord1075 PaperI.RelDFA ATG.GrammarClosed
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

/-- Two distinct actual parse nodes with the same grammar variable, and
    the exact factor lengths induced by their nested intervals. -/
def Decomposition (M:Model)(q n N p a o i u v x y z:M.Num)(P:M.Str):Prop :=
    strict M o N ∧ strict M i N ∧ strict M o i ∧
    Label M (capM M q n N) P o a ∧ Label M (capM M q n N) P i a ∧
    Span M (capM M q n N) P o u (M.add (M.add (M.add u v) x) y) ∧
    Span M (capM M q n N) P i (M.add u v) (M.add (M.add u v) x) ∧
    Factor M n p u v x y z ∧ strict M M.zero x

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(S:SEnv M)
include F HV S
variable {q n N:M.Num}{P W T B:M.Str}(HC:Check M q n N P W T B)
include HC

theorem pumping_decomposition (HT:PowerTotal M S)(cap:M.Num)(hCap:Rel M cnExp S q cap)
    (hn:M.le (M.add cap cap) n):
    ∃ a o i u v x y z:M.Num,Decomposition M q n N (M.add cap cap) a o i u v x y z P := by
  obtain ⟨D,R,t,ii,jj,o,i,a,du,dv,hRun,L,hH,hi,hj,hij,hA,hV,hoi,hLabelO,hLabelI,hLen,hBound⟩:=
    pumping_pair F HV S HC HT cap hCap hn
  have hOuter:=hA.1
  have hInner:=hV.1
  obtain ⟨lo,ho,hSO,hOut⟩:=hA.2.2
  obtain ⟨li,hii,hSI,hIn⟩:=hV.2.2
  have hTime:=le_trans F HV S _ _ _ (add_le_add_left F HV S _ _ _ hj) hH
  have hPrior:=add_le_add_left F HV S ii jj t hij.1
  obtain ⟨hLo,hHi⟩ := larger_run_nested F HV S HC L hTime hPrior hOuter hInner hA.2.1 hV.2.1 hSO hSI
  have hHn: M.le ho n:=(span_valid F HV S HC hOuter hSO).2
  obtain ⟨u,v,x,y,z,hFactor,hu,hFirst,hx,hMiddle,hLast,hSum⟩:=
    factor_from_nested F HV S n (M.add cap cap) lo li hii ho du dv hLo hHi hHn hOut hIn hLen hBound
  have hPos:strict M M.zero x := by
    rw [hx]
    exact (at_positive F HV S HC L hTime hV).1
  refine ⟨a,o,i,u,v,x,y,z,hOuter,hInner,hoi,hLabelO,hLabelI,?_,?_,hFactor,hPos⟩
  · rw [hLast,hu]
    exact hSO
  · rw [hMiddle,hFirst]
    exact hSI

theorem decomposition_repeat {p a o i u v x y z:M.Num}
    (HD:Decomposition M q n N p a o i u v x y z P)(k:M.Num):
    ∃ W':M.Str,Marked M (RepLength M k u v x y z) W' ∧
      Repeat M (RepLength M k u v x y z) k u v x y z W W' ∧
      strict M M.zero (RepLength M k u v x y z) := by
  obtain ⟨W',hw,hr⟩:=actual_repeat_word F HV S k u v x y z W
  exact ⟨W',hw,hr,rep_length_positive F HV S k u v x y z HD.2.2.2.2.2.2.2.2⟩

#print axioms pumping_decomposition
#print axioms decomposition_repeat
end
end ATG.PaperIPumpingDecomposition1076
