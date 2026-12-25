import PaperIVClockTokens1092
import PaperIVNativeOracleBridge1091
namespace ATG.PaperIVCompilerBudget1092
open ATG.PaperIVClockTokens1092 ATG.PaperIVCompiler1090
open ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeTableauCount1088
open ATG.PaperIVVerifier1088 ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1080
open ATG.PaperIVNativeCoordinate1089 ATG.PaperIVOracleBudget1091
open PNP.Complexity.Polynomial

def D (V : ClockVerifier) (L : Nat) := eval V.width L
def T (V : ClockVerifier) (L : Nat) := eval V.clock (inputClockArg V L)
def B (V : ClockVerifier) (L : Nat) := 2*L+2+D V L+T V L
def F (V : ClockVerifier) (L : Nat) := V.states+6+10*(B V L+1)
def N (V : ClockVerifier) (L : Nat) :=
  D V L+F V L+8*F V L+(T V L+1)*(4*F V L*(12+40*V.states))

theorem D_poly (V : ClockVerifier) : PolyDom (D V) := polyDom_eval V.width
theorem T_poly (V : ClockVerifier) : PolyDom (T V) :=
  polyDom_comp (f:=fun n=>eval V.clock n) (g:=inputClockArg V) (polyDom_eval V.clock) (inputClockArg_poly V)
theorem B_poly (V : ClockVerifier) : PolyDom (B V) :=
  polyDom_add (polyDom_add (polyDom_add (polyDom_mul (polyDom_const 2) polyDom_id)
    (polyDom_const 2)) (D_poly V)) (T_poly V)
theorem F_poly (V : ClockVerifier) : PolyDom (F V) :=
  polyDom_add (polyDom_add (polyDom_const V.states) (polyDom_const 6))
    (polyDom_mul (polyDom_const 10) (polyDom_add (B_poly V) (polyDom_const 1)))
theorem N_poly (V : ClockVerifier) : PolyDom (N V) :=
  polyDom_add (polyDom_add (polyDom_add (D_poly V) (F_poly V))
    (polyDom_mul (polyDom_const 8) (F_poly V)))
    (polyDom_mul (polyDom_add (T_poly V) (polyDom_const 1))
      (polyDom_mul (polyDom_mul (polyDom_const 4) (F_poly V)) (polyDom_const (12+40*V.states))))

def nativeCompileBudget (V : ClockVerifier) (L : Nat) :=
  clockTokensBudget V L+
  compileBudget V.states L (D V L) (T V L) (F V L) (B V L) (N V L)+
  serializeBudget (D V L) (N V L)

theorem nativeCompileBudget_poly (V : ClockVerifier) : PolyDom (nativeCompileBudget V) := by
  unfold nativeCompileBudget compileBudget initBudget stepBudget serializeBudget
  exact (polyDom_add (polyDom_add (clockTokensBudget_poly V) (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul (F_poly V) (polyDom_add (polyDom_add (polyDom_add (polyDom_mul (polyDom_const 2) (polyDom_const V.states)) (polyDom_mul (polyDom_const 2) polyDom_id)) (D_poly V)) (polyDom_const 8)))) (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul (polyDom_mul (polyDom_const 2) (F_poly V)) (polyDom_mul (polyDom_const 200) (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3)))) (polyDom_mul (F_poly V) (polyDom_add (polyDom_mul (polyDom_const 100) (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3)) (polyDom_const 1))))) (polyDom_mul (polyDom_const 2) polyDom_id)) (polyDom_const 3)) (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul (F_poly V) (polyDom_add (polyDom_mul (polyDom_add (polyDom_const 12) (polyDom_mul (polyDom_const 40) (polyDom_const V.states))) (polyDom_add (polyDom_const 2) (polyDom_mul (F_poly V) (polyDom_add (polyDom_add (polyDom_const V.states) (B_poly V)) (polyDom_const 6))))) (polyDom_const 1)))) (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul (polyDom_mul (F_poly V) (polyDom_add (polyDom_const 12) (polyDom_mul (polyDom_const 40) (polyDom_const V.states)))) (polyDom_mul (polyDom_const 200) (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3)))) (polyDom_mul (F_poly V) (polyDom_add (polyDom_mul (polyDom_const 100) (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3)) (polyDom_const 1)))))) (polyDom_add (polyDom_const 1) (polyDom_mul (T_poly V) (polyDom_add (polyDom_mul (polyDom_const 60) (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3)) (polyDom_const 1))))) (polyDom_add (polyDom_const 1) (polyDom_mul (F_poly V) (polyDom_add (polyDom_add (polyDom_const V.states) (B_poly V)) (polyDom_const 6))))) (polyDom_mul (polyDom_add (F_poly V) (polyDom_const 1)) (polyDom_add (polyDom_add (D_poly V) (N_poly V)) (polyDom_const 1))))) (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul (polyDom_add (polyDom_mul (polyDom_const 3) (N_poly V)) (polyDom_const 1)) (polyDom_add (polyDom_add (polyDom_add (polyDom_add (D_poly V) (N_poly V)) (polyDom_const 6)) (polyDom_const 2)) (polyDom_mul (polyDom_add (polyDom_add (D_poly V) (N_poly V)) (polyDom_const 6)) (polyDom_add (polyDom_add (polyDom_add (D_poly V) (N_poly V)) (polyDom_const 6)) (polyDom_const 2)))))) (polyDom_mul (polyDom_const 2) (D_poly V))) (polyDom_mul (polyDom_const 2) (N_poly V))) (polyDom_const 6)))

/-- Clock and width counters are produced from the actual input by unary
Horner passes before literal circuit serialization. The native polynomial
dominates the cumulative measured passes, not just the output size. -/
def nativeCircuitRun (V : ClockVerifier) (x : List Bool) : PackRun :=
  let c := clockTokens V x
  let r := emitVerifierInput V.tm x c.w.length c.t.length
  ⟨r.bits,c.ticks+r.ticks⟩

theorem nativeCircuitRun_exact (V : ClockVerifier) (x : List Bool) :
    (nativeCircuitRun V x).bits =
      ATG.PaperIVCounting1088.circuitInput (compiled V x).G (outputWire (compiled V x).out) ∧
    (nativeCircuitRun V x).ticks ≤ nativeCompileBudget V x.length := by
  have hc := clockTokens_exact V x
  have hD : (clockTokens V x).w.length=width V x := by rw [hc.1]; simp [u,width]
  have hT : (clockTokens V x).t.length=clockBudget V x := by rw [hc.2.1]; simp [u]
  have hF : (fields V.states (verifierB x (width V x) (clockBudget V x))).length=F V x.length := by
    rw [fields_length]; rfl
  have hN : compilerBound V.tm x (width V x) (clockBudget V x)=N V x.length := by
    unfold compilerBound N
    rw [hF]; rfl
  simp only [nativeCircuitRun,hD,hT,hc.2.2]
  refine ⟨emitVerifierInput_exact _ _ _ _,?_⟩
  have h := emitVerifierInput_cost V.tm x (width V x) (clockBudget V x)
  dsimp only at h
  rw [hF,hN] at h
  unfold nativeCompileBudget
  have h' := Nat.add_le_add_left h (clockTokensBudget V x.length)
  simpa only [D,T,B,inputClockArg,clockBudget,width,verifierB,Nat.add_assoc] using h'

theorem nativeCircuitRun_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x,
      (nativeCircuitRun V x).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩ := nativeCompileBudget_poly V
  exact ⟨p,fun x=>(nativeCircuitRun_exact V x).2.trans (hp x.length)⟩

#print axioms D_poly
#print axioms T_poly
#print axioms B_poly
#print axioms F_poly
#print axioms N_poly
#print axioms nativeCompileBudget_poly
#print axioms nativeCircuitRun_exact
#print axioms nativeCircuitRun_polynomial
end ATG.PaperIVCompilerBudget1092
