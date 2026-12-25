import PaperIVCompilerTotal1091
import PaperIVOracleBudget1091
import PaperIVUnaryModArith1090
namespace ATG.PaperIVClockTokens1092
open ATG.PaperIVCompiler1090 ATG.PaperIVUnaryModArith1090
open PNP.Complexity.Polynomial ATG.PaperIVOracleBudget1091

/-- Actual input cells are counted by a unary token scan. -/
def inputToken : List Bool → Run
  | [] => ⟨[],1⟩
  | _::xs => let r := inputToken xs; ⟨()::r.value,r.ticks+1⟩
theorem inputToken_exact (x : List Bool) :
    (inputToken x).value=u x.length ∧ (inputToken x).ticks=x.length+1 := by
  induction x with
  | nil => simp [inputToken,u]
  | cons b x ih => simp [inputToken,ih.1,ih.2,u,List.replicate_succ]

/-- Polynomial coefficients are fixed machine constants. The input is a
unary buffer; the Horner recurrence copies cells, not decoded integers. -/
def evalToken (p : List Nat) (x : U) : Run :=
  match p with
  | [] => ⟨[],1⟩
  | a::ps =>
    let r := evalToken ps x
    let y := times x r.value
    ⟨u a++y,r.ticks+4*(x.length+1)*(r.value.length+1)+a+1⟩

def evalTokenBudget (p : List Nat) (L : Nat) : Nat :=
  match p with
  | [] => 1
  | a::ps => evalTokenBudget ps L+4*(L+1)*(eval ps L+1)+a+1

theorem evalToken_exact (p : List Nat) (x : U) :
    (evalToken p x).value=u (eval p x.length) ∧
    (evalToken p x).ticks=evalTokenBudget p x.length := by
  induction p with
  | nil => simp [evalToken,evalTokenBudget,eval,u]
  | cons a ps ih =>
    obtain ⟨he,ht⟩ := ih
    have h : times x (u (eval ps x.length))=u (x.length*eval ps x.length) := by
      apply List.ext_getElem
      · simp [u,times_length]
      · intros; exact Subsingleton.elim _ _
    simp only [evalToken,he,ht,h,evalTokenBudget,eval]; simp [u]

theorem evalTokenBudget_poly (p : List Nat) : PolyDom (evalTokenBudget p) := by
  induction p with
  | nil => exact polyDom_const 1
  | cons a ps ih =>
    change PolyDom (fun L => evalTokenBudget ps L+4*(L+1)*(eval ps L+1)+a+1)
    exact polyDom_add (polyDom_add (polyDom_add ih
      (polyDom_mul (polyDom_mul (polyDom_const 4) (polyDom_add polyDom_id (polyDom_const 1)))
        (polyDom_add (polyDom_eval ps) (polyDom_const 1)))) (polyDom_const a)) (polyDom_const 1)

open ATG.PaperIVNativeCounting1088
structure ClockTokens where
  w : U
  t : U
  ticks : Nat

def clockTokens (V : ClockVerifier) (x : List Bool) : ClockTokens :=
  let l := inputToken x
  let d := evalToken V.width l.value
  let z := l.value++l.value++u 2++d.value
  let t := evalToken V.clock z
  ⟨d.value,t.value,l.ticks+d.ticks+4*(z.length+1)+t.ticks⟩

def inputClockArg (V : ClockVerifier) (L : Nat) :=
  2*L+2+eval V.width L

def clockTokensBudget (V : ClockVerifier) (L : Nat) :=
  L+1+evalTokenBudget V.width L+4*(inputClockArg V L+1)+
    evalTokenBudget V.clock (inputClockArg V L)

theorem clockTokens_exact (V : ClockVerifier) (x : List Bool) :
    (clockTokens V x).w=u (eval V.width x.length) ∧
    (clockTokens V x).t=u (clockBudget V x) ∧
    (clockTokens V x).ticks=clockTokensBudget V x.length := by
  unfold clockTokens
  simp only [inputToken_exact,evalToken_exact, u, List.length_replicate,List.length_append]
  simp [clockBudget,inputClockArg,clockTokensBudget,Nat.two_mul]

theorem inputClockArg_poly (V : ClockVerifier) : PolyDom (inputClockArg V) :=
  polyDom_add (polyDom_add (polyDom_mul (polyDom_const 2) polyDom_id) (polyDom_const 2)) (polyDom_eval V.width)

theorem polyDom_comp {f g : Nat→Nat} (hf : PolyDom f) (hg : PolyDom g) : PolyDom (fun n=>f (g n)) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨compose p q,fun n => ?_⟩
  rw [eval_compose]
  exact (hp _).trans (eval_mono p (hq n))

theorem clockTokensBudget_poly (V : ClockVerifier) : PolyDom (clockTokensBudget V) := by
  unfold clockTokensBudget
  exact polyDom_add (polyDom_add (polyDom_add (polyDom_add polyDom_id (polyDom_const 1))
    (evalTokenBudget_poly V.width)) (polyDom_mul (polyDom_const 4)
      (polyDom_add (inputClockArg_poly V) (polyDom_const 1))))
    (polyDom_comp (evalTokenBudget_poly V.clock) (inputClockArg_poly V))

#print axioms inputToken_exact
#print axioms evalToken_exact
#print axioms evalTokenBudget_poly
#print axioms clockTokens_exact
#print axioms inputClockArg_poly
#print axioms polyDom_comp
#print axioms clockTokensBudget_poly
end ATG.PaperIVClockTokens1092
