import PaperIVCompilerBudget1092
import PaperIVCompilerCNFEmit1092
namespace ATG.PaperIVNativeSource1092
set_option maxHeartbeats 1500000
open ATG.PaperIVClockTokens1092 ATG.PaperIVCompilerBudget1092 ATG.PaperIVCompiler1090
open ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeTableauCount1088
open ATG.PaperIVNativeCoordinate1089 ATG.PaperIVNativeOracleBridge1091
open ATG.PaperIVVerifier1088 ATG.PaperIVExprProgram1089
open ATG.PaperIVOracleBudget1091 ATG.PaperIVRawCNF1090 ATG.PaperIVCoordinate1087
open PNP.Complexity.Polynomial

def sourceEmitBudget (U : Nat) :=
  let V := U+1
  let M := 2+U*8
  let W := 2*V+1
  (1+U*32*(3*V+5))+(1+M*(6*V+14))+
       (1+(M*3)*(W+2+(2*V)*(W+2)))+V+M+10

theorem sourceEmitBudget_mono {U R : Nat} (h : U≤R) :
    sourceEmitBudget U≤sourceEmitBudget R := by
  unfold sourceEmitBudget; dsimp only; gcongr

theorem sourceEmitBudget_poly (f : Nat→Nat) (hf : PolyDom f) :
    PolyDom (fun L=>sourceEmitBudget (f L)) := by
  let V := fun L=>f L+1
  let M := fun L=>2+f L*8
  let W := fun L=>2*V L+1
  have hV : PolyDom V := polyDom_add hf (polyDom_const 1)
  have hM : PolyDom M := polyDom_add (polyDom_const 2) (polyDom_mul hf (polyDom_const 8))
  have hW : PolyDom W := polyDom_add (polyDom_mul (polyDom_const 2) hV) (polyDom_const 1)
  exact (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul (polyDom_mul hf (polyDom_const 32)) (polyDom_add (polyDom_mul (polyDom_const 3) hV) (polyDom_const 5)))) (polyDom_add (polyDom_const 1) (polyDom_mul hM (polyDom_add (polyDom_mul (polyDom_const 6) hV) (polyDom_const 14))))) (polyDom_add (polyDom_const 1) (polyDom_mul (polyDom_mul hM (polyDom_const 3)) (polyDom_add (polyDom_add hW (polyDom_const 2)) (polyDom_mul (polyDom_mul (polyDom_const 2) hV) (polyDom_add hW (polyDom_const 2))))))) hV) hM) (polyDom_const 10))

def nativeCNFRun (V : ClockVerifier) (x : List Bool) : PackRun :=
  let c := clockTokens V x
  let r := fullRaw V.tm x c.w.length c.t.length
  let s := emitSource c.w r.result
  ⟨s.bits,c.ticks+r.ticks+s.ticks⟩

def nativeCNFBudget (V : ClockVerifier) (L : Nat) :=
  nativeCompileBudget V L+sourceEmitBudget (D V L+gateBound V L)

theorem nativeCNFBudget_poly (V : ClockVerifier) : PolyDom (nativeCNFBudget V) :=
  polyDom_add (nativeCompileBudget_poly V)
    (sourceEmitBudget_poly _ (polyDom_add (D_poly V) (gateBound_poly V)))

theorem nativeCNFRun_exact (V : ClockVerifier) (x : List Bool) :
    (nativeCNFRun V x).bits=nativeSource V x ∧
      (nativeCNFRun V x).ticks≤nativeCNFBudget V x.length := by
  have hc := clockTokens_exact V x
  have hD : (clockTokens V x).w.length=width V x := by rw [hc.1]; simp [u,width]
  have hT : (clockTokens V x).t.length=clockBudget V x := by rw [hc.2.1]; simp [u]
  have hW : (clockTokens V x).w=u (width V x) := hc.1
  have hF : (fields V.states (verifierB x (width V x) (clockBudget V x))).length=F V x.length := by
    rw [fields_length]; rfl
  have hN : compilerBound V.tm x (width V x) (clockBudget V x)=N V x.length := by
    unfold compilerBound N
    rw [hF]; rfl
  have hd' : (u (width V x)).length=width V x := by simp [u]
  simp only [nativeCNFRun,hT,hW,hd',hc.2.2,fullRaw_exact]
  refine ⟨?_,?_⟩
  · exact emitSource_exact (compiled V x)
  · have hr := fullRaw_cost V.tm x (width V x) (clockBudget V x)
    dsimp only at hr
    rw [hF,hN] at hr
    have hb : (emitSource (u (width V x)) (rawSingle (compiled V x))).ticks ≤
        sourceEmitBudget (width V x+(compiled V x).gates) := emitSource_cost _
    have hdom : width V x+(compiled V x).gates≤D V x.length+gateBound V x.length := by
      have h := compiled_bound V x
      exact Nat.add_le_add_left h _
    have hs := hb.trans (sourceEmitBudget_mono hdom)
    change (emitSource (u (width V x)) (rawSingle (verifierCompiled V.tm x (width V x) (clockBudget V x)))).ticks≤_ at hs
    unfold nativeCNFBudget nativeCompileBudget
    have ha := Nat.add_le_add (Nat.add_le_add_left hr (clockTokensBudget V x.length)) hs
    simp only [D,T,B,inputClockArg,clockBudget,width,verifierB,Nat.add_assoc] at ha ⊢
    omega

theorem nativeCNFRun_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x,
      (nativeCNFRun V x).bits=nativeSource V x ∧
      (nativeCNFRun V x).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩ := nativeCNFBudget_poly V
  exact ⟨p,fun x=>⟨(nativeCNFRun_exact V x).1,(nativeCNFRun_exact V x).2.trans (hp x.length)⟩⟩

/-- Literal binary CNF then existing raw geometric query emitter; the
count-preserving reduction uses these actual serialized outputs. -/
def nativeQueryRun (V : ClockVerifier) (x : List Bool) : PackRun :=
  let r := nativeCNFRun V x
  ⟨rawReduction r.bits,r.ticks+rawReductionTicks r.bits⟩

theorem nativeQueryRun_exact (V : ClockVerifier) (x : List Bool) (d : Nat) (hd : 2≤d) :
    (nativeQueryRun V x).bits=nativeQuery V x ∧
      acceptedCount d (nativeQueryRun V x).bits=nativeCount V x := by
  have h : (nativeQueryRun V x).bits=nativeQuery V x := by
    simp only [nativeQueryRun,(nativeCNFRun_exact V x).1,(rawReduction_polynomial _).1]
    rfl
  exact ⟨h,h ▸ native_query_count V x d hd⟩

theorem nativeQueryRun_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x,
      (nativeQueryRun V x).ticks≤eval p x.length := by
  have hdom : PolyDom (fun L=>nativeCNFBudget V L+600*(nativeSourceBudget V L+1)^4) :=
    polyDom_add (nativeCNFBudget_poly V) (polyDom_mul (polyDom_const 600)
      (polyDom_pow _ (polyDom_add (nativeSourceBudget_poly V) (polyDom_const 1)) 4))
  obtain ⟨p,hp⟩ := hdom
  refine ⟨p,fun x=>?_⟩
  apply Nat.le_trans _ (hp x.length)
  have hs := (rawReduction_polynomial (nativeCNFRun V x).bits).2
  have hl := native_source_size_bound V x
  rw [←(nativeCNFRun_exact V x).1] at hl
  have hm : 600*((nativeCNFRun V x).bits.length+1)^4 ≤ 600*(nativeSourceBudget V x.length+1)^4 := by gcongr
  exact Nat.add_le_add (nativeCNFRun_exact V x).2 (hs.trans hm)

#print axioms sourceEmitBudget_mono
#print axioms sourceEmitBudget_poly
#print axioms nativeCNFBudget_poly
#print axioms nativeCNFRun_exact
#print axioms nativeCNFRun_polynomial
#print axioms nativeQueryRun_exact
#print axioms nativeQueryRun_polynomial
end ATG.PaperIVNativeSource1092
