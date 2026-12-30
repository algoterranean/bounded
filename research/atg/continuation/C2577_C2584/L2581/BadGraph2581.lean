import TerminalTotal2581
namespace ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open Arithmetic (feval push teval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P

def markMap : TS
  | 0=>.var 3
  | _=>.var 7

def satMap : TS
  | 0=>.var 2
  | _=>.var 7

def termMap (v:Bool):TS
  | 0=>if v then .var 1 else .var 0
  | 1=>.var 5
  | 2=>.var 7
  | _=>.var 6

def bitD1 (i:Nat):DFormula:=.eq (.var i) (.succ .zero)

-- Free output0,e1,d2,z3. Bind marker, SAT, YES-terminal, NO-terminal.
-- After these: no0,yes1,sat2,mark3,out4,e5,d6,z7.
def badD : DFormula :=
  .ex (.ex (.ex (.ex (dand
    (dand (dand (substF markMap markCheckD) (substF satMap satScanD))
      (dand (substF (termMap true) (terminalScanD true)) (substF (termMap false) (terminalScanD false))))
    (boolD (.var 4) (dand (bitD1 3)
      (.neg (dor (dand (bitD1 1) (bitD1 2)) (dand (bitD1 0) (.neg (bitD1 2)))))))))))

def badEnv (o e d z:A.α):A.Env
  | 0=>o
  | 1=>e
  | 2=>d
  | _=>z

theorem markGraph_bool (z v:A.α):
    feval E (push v (fun _=>z)) markCheckD↔BoolRel A v (Check A P markCheckD (fun _=>z)) := by
  unfold Check markCheckD
  rw [checker_graph_eval A P,checker_graph_eval A P]
  exact boolRel_congr A _ (by
    constructor
    · intro h;exact Or.inl ⟨h,rfl⟩
    · rintro (⟨h,_⟩|⟨_,h⟩)
      · exact h
      · exact False.elim ((C0).noZero A.zero h))

theorem badD_eval (o e d z:A.α):
    feval E (badEnv A o e d z) badD ↔ BoolRel A o (NumericBad A P e d z) := by
  let ρ:=badEnv A o e d z
  unfold badD
  change (∃m s y n,feval E (push n (push y (push s (push m ρ)))) (dand _ _))↔_
  have hm (m s y n:A.α):Arithmetic.envT E (push n (push y (push s (push m ρ)))) markMap=push m (fun _=>z):=by
    funext i;cases i <;> rfl
  have hs (m s y n:A.α):Arithmetic.envT E (push n (push y (push s (push m ρ)))) satMap=push s (fun _=>z):=by
    funext i;cases i <;> rfl
  have hy (m s y n:A.α):Arithmetic.envT E (push n (push y (push s (push m ρ)))) (termMap true)=termInputEnv A y e z d:=by
    funext i;rcases i with _|_|_|i <;> rfl
  have hn (m s y n:A.α):Arithmetic.envT E (push n (push y (push s (push m ρ)))) (termMap false)=termInputEnv A n e z d:=by
    funext i;rcases i with _|_|_|i <;> rfl
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,hm,hs,hy,hn]
  simp only [boolD_eval A P]
  have hlogic(m s y n:A.α):
      feval E (push n (push y (push s (push m ρ))))
        (dand (bitD1 3) (.neg (dor (dand (bitD1 1) (bitD1 2)) (dand (bitD1 0) (.neg (bitD1 2)))))) ↔
      (m=oneA A∧¬((y=oneA A∧s=oneA A)∨(n=oneA A∧¬s=oneA A))) := by
    rw [Arithmetic.dand_eval]
    change (_∧¬feval E _ (dor _ _))↔_
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval]
    rfl
  change (∃m s y n,
    ((feval E (push m (fun _=>z)) markCheckD ∧ feval E (push s (fun _=>z)) satScanD)∧
      feval E (termInputEnv A y e z d) (terminalScanD true) ∧ feval E (termInputEnv A n e z d) (terminalScanD false))∧
      BoolRel A o (feval E (push n (push y (push s (push m ρ))))
        (dand (bitD1 3) (.neg (dor (dand (bitD1 1) (bitD1 2)) (dand (bitD1 0) (.neg (bitD1 2))))))))↔_
  simp only [markGraph_bool A P,satScanD_eval A P,terminalScanD_eval A P,hlogic]
  change (∃m s y n,
    ((BoolRel A m (Check A P markCheckD (fun _=>z))∧BoolRel A s (NumericSat A P z))∧
      BoolRel A y (NumericTerminal A P true e z d)∧BoolRel A n (NumericTerminal A P false e z d))∧
      BoolRel A o (m=oneA A∧¬((y=oneA A∧s=oneA A)∨(n=oneA A∧¬s=oneA A))))↔_
  unfold NumericBad
  constructor
  · rintro ⟨m,s,y,n,⟨⟨hm,hs⟩,hy,hn⟩,ho⟩
    rwa [propext (boolRel_one A P _ _ hm),propext (boolRel_one A P _ _ hs),
      propext (boolRel_one A P _ _ hy),propext (boolRel_one A P _ _ hn)] at ho
  · intro ho
    obtain ⟨m,hm⟩:=boolRel_total A (Check A P markCheckD (fun _=>z))
    obtain ⟨s,hs⟩:=boolRel_total A (NumericSat A P z)
    obtain ⟨y,hy⟩:=boolRel_total A (NumericTerminal A P true e z d)
    obtain ⟨n,hn⟩:=boolRel_total A (NumericTerminal A P false e z d)
    refine ⟨m,s,y,n,⟨⟨hm,hs⟩,hy,hn⟩,?_⟩
    rwa [propext (boolRel_one A P _ _ hm),propext (boolRel_one A P _ _ hs),
      propext (boolRel_one A P _ _ hy),propext (boolRel_one A P _ _ hn)]

theorem badD_total_unique (e d z:A.α):
    ∃o,feval E (badEnv A o e d z) badD∧
      ∀ w, feval E (badEnv A w e d z) badD → w = o := by
  obtain ⟨o,h⟩:=boolRel_total A (NumericBad A P e d z)
  exact ⟨o,(badD_eval A P _ _ _ _).mpr h,fun w hw=>boolRel_unique A _ _ _ ((badD_eval A P _ _ _ _).mp hw) h⟩

-- Literal arithmetic sentence with one total deterministic Bad checker.
-- Bind e,d,z; current z0,d1,e2. Map graph output to the constant zero.
def noBadMap : TS
  | 0=>.zero
  | 1=>.var 2
  | 2=>.var 1
  | _=>.var 0

def PA_NoBad : DFormula :=
  .ex (.ex (dand (dle (.succ .zero) (.var 0)) (.all (substF noBadMap badD))))

include P in
theorem actual_PA_noBad_iff (ρ:A.Env):
    feval A ρ PA_TDec↔feval A ρ PA_NoBad := by
  rw [numericD_exact A P,numericD_no_separate_valid A P,←feval_expanded A C0]
  unfold PA_NoBad
  change _↔(∃e d,feval E (push d (push e ρ)) (dand _ _))
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E (expanded_base A C0)]
  have he (e d z:A.α):Arithmetic.envT E (push z (push d (push e ρ))) noBadMap=badEnv A A.zero e d z:=by
    funext i;rcases i with _|_|_|i <;> rfl
  constructor
  · rintro ⟨e,d,hd,h⟩
    refine ⟨e,d,hd,?_⟩
    intro z
    rw [Arithmetic.substF_eval,he,badD_eval A P]
    exact Or.inr ⟨h z,rfl⟩
  · rintro ⟨e,d,hd,h⟩
    refine ⟨e,d,hd,?_⟩
    intro z hn
    have h0:=h z
    rw [Arithmetic.substF_eval,he,badD_eval A P] at h0
    rcases h0 with ⟨_,h⟩|⟨h,_⟩
    · exact (C0).noZero A.zero h.symm
    · exact h hn

#print axioms badD_eval
#print axioms badD_total_unique
#print axioms actual_PA_noBad_iff
end ATG.PAResearch.L2581
