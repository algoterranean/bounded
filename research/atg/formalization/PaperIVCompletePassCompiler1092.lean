import PaperIVActualCompiler1092
import PaperIVCompilerActual1092
namespace ATG.PaperIVCompletePassCompiler1092
open ATG.PaperIVClockTokens1092 ATG.PaperIVCompilerBudget1092 ATG.PaperIVCompiler1090
open ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeTableauCount1088
open ATG.PaperIVNativeCoordinate1089 ATG.PaperIVNativeOracleBridge1091
open ATG.PaperIVNativeSource1092 ATG.PaperIVNativeFullOracle1092
open ATG.PaperIVFullOracleProtocol1091 ATG.PaperIVSourceRequests1091 ATG.PaperIVReplyCollect1091
open ATG.PaperIVVerifier1088 ATG.PaperIVExprProgram1089
open ATG.PaperIVOracleBudget1091 ATG.PaperIVRawCNF1090 ATG.PaperIVCoordinate1087
open ATG.PaperIVCRTBitFold1089 ATG.BinaryPVCut PNP.Complexity.Polynomial PNP.TM

def passExtra (V : ClockVerifier) (L : Nat) := extraTemplateBudget V.states (B V L) (F V L)
theorem passExtra_poly (V : ClockVerifier) : PolyDom (passExtra V) := by
  unfold passExtra extraTemplateBudget
  exact polyDom_add (polyDom_add
    (polyDom_mul (polyDom_const 300) (polyDom_pow _ (polyDom_add
      (polyDom_add (polyDom_const V.states) (B_poly V)) (polyDom_const 4)) 2))
    (polyDom_const (20*(V.states+1)^2)))
    (polyDom_mul (F_poly V) (polyDom_add (polyDom_const 1)
      (polyDom_mul (polyDom_const ((4*V.states+1)*20)) (polyDom_add
        (polyDom_add (polyDom_const V.states) (B_poly V)) (polyDom_const 6)))))

def completeCNF (V : ClockVerifier) (x : List Bool) : PackRun :=
  let c := clockTokens V x
  let r := ATG.PaperIVCompiler1090.fullRawActual V.tm x c.w.length c.t.length
  let s := emitSource c.w r.result
  ⟨s.bits,c.ticks+r.ticks+s.ticks⟩

theorem completeCNF_exact (V : ClockVerifier) (x : List Bool) :
    (completeCNF V x).bits=nativeSource V x ∧
    (completeCNF V x).ticks≤nativeCNFBudget V x.length+passExtra V x.length := by
  have hc := clockTokens_exact V x
  have hT : (clockTokens V x).t.length=clockBudget V x := by rw [hc.2.1]; simp [u]
  have hW : (clockTokens V x).w=u (width V x) := hc.1
  have hd' : (u (width V x)).length=width V x := by simp [u]
  have hF : (fields V.states (verifierB x (width V x) (clockBudget V x))).length=F V x.length := by
    rw [fields_length]; rfl
  have hN : compilerBound V.tm x (width V x) (clockBudget V x)=N V x.length := by
    unfold compilerBound N
    rw [hF]; rfl
  simp only [completeCNF,hT,hW,hd',hc.2.2,fullRawActual_exact]
  refine ⟨?_,?_⟩
  · exact emitSource_exact (compiled V x)
  · have hr := fullRawActual_cost V.tm x (width V x) (clockBudget V x)
    dsimp only at hr
    rw [hF,hN] at hr
    have hb : (emitSource (u (width V x)) (rawSingle (compiled V x))).ticks ≤
      sourceEmitBudget (width V x+(compiled V x).gates) := emitSource_cost _
    have hdom : width V x+(compiled V x).gates≤D V x.length+gateBound V x.length :=
      Nat.add_le_add_left (compiled_bound V x) _
    have hs := hb.trans (sourceEmitBudget_mono hdom)
    change (emitSource (u (width V x)) (rawSingle (verifierCompiled V.tm x (width V x) (clockBudget V x)))).ticks≤_ at hs
    unfold nativeCNFBudget nativeCompileBudget passExtra
    have ha := Nat.add_le_add (Nat.add_le_add_left hr (clockTokensBudget V x.length)) hs
    simp only [D,T,B,inputClockArg,clockBudget,width,verifierB,Nat.add_assoc] at ha ⊢
    omega

theorem completeCNF_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x,
      (completeCNF V x).bits=nativeSource V x ∧
      (completeCNF V x).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩:=polyDom_add (nativeCNFBudget_poly V) (passExtra_poly V)
  exact ⟨p,fun x=>⟨(completeCNF_exact V x).1,(completeCNF_exact V x).2.trans (hp x.length)⟩⟩

def completeNativeOracle (V : ClockVerifier) (x : List Bool) (O : List Bool→List Unit) : CRTState :=
  let c:=completeCNF V x
  let r:=fullProtocol c.bits O
  ⟨r.modulus,r.answer,c.ticks+r.ticks⟩

theorem completeNativeOracle_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x O,
      (∀ s∈(sourceRequests (completeCNF V x).bits).requests,answerOK O s) →
      decodeBits (completeNativeOracle V x O).answer=nativeCount V x ∧
      (completeNativeOracle V x O).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩:=completeCNF_polynomial V
  obtain ⟨q,hq⟩:=native_protocol_correct V
  refine ⟨add p q,?_⟩
  intro x O h
  obtain ⟨he,ht⟩:=hp x
  rw [he] at h
  obtain ⟨ho,hb⟩:=hq x O h
  simp only [completeNativeOracle,he,eval_add]
  exact ⟨ho,Nat.add_le_add ht hb⟩

def completeQuery (V : ClockVerifier) (x : List Bool) : PackRun :=
  let c:=completeCNF V x
  ⟨rawReduction c.bits,c.ticks+rawReductionTicks c.bits⟩

theorem completeQuery_exact (V : ClockVerifier) (x : List Bool) (d : Nat) (hd : 2≤d) :
    (completeQuery V x).bits=nativeQuery V x ∧
      acceptedCount d (completeQuery V x).bits=nativeCount V x := by
  have he : (completeQuery V x).bits=nativeQuery V x := by
    simp only [completeQuery,(completeCNF_exact V x).1,(rawReduction_polynomial _).1]
    rfl
  exact ⟨he,he ▸ native_query_count V x d hd⟩

theorem completeQuery_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x,
      (completeQuery V x).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩ := completeCNF_polynomial V
  obtain ⟨q,hq⟩ := nativeSourceBudget_poly V
  obtain ⟨r,hr⟩ := polyDom_mul (polyDom_const 600) (polyDom_pow _ (polyDom_add (polyDom_eval q) (polyDom_const 1)) 4)
  refine ⟨add p r,fun x=>?_⟩
  have h := (rawReduction_polynomial (completeCNF V x).bits).2
  have hl := native_source_size_bound V x
  rw [←(hp x).1] at hl
  have hlen:=hl.trans (hq x.length)
  have hm : 600*((completeCNF V x).bits.length+1)^4 ≤ 600*(eval q x.length+1)^4 := by gcongr
  rw [eval_add]
  exact Nat.add_le_add (hp x).2 (h.trans (hm.trans (hr x.length)))

#print axioms passExtra_poly
#print axioms completeCNF_exact
#print axioms completeCNF_polynomial
#print axioms completeNativeOracle_polynomial
#print axioms completeQuery_exact
#print axioms completeQuery_polynomial
end ATG.PaperIVCompletePassCompiler1092
