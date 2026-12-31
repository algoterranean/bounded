import Outcome3277
namespace ATG.PAResearch.L3277
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3269 ATG.PAResearch.L2621
open Arithmetic (feval push)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C

-- Free [o,e,F,d]; bind y,n; [n,y,o,e,F,d].
def runMap3277(v:Bool):TS
  | 0=>if v then .var 1 else .var 0
  | 1=>.var 3
  | 2=>.var 4
  | _=>.var 5
def runGraph3277:DFormula:=
  .ex (.ex (dand
    (dand (substF (runMap3277 true) (terminalScanD true))
          (substF (runMap3277 false) (terminalScanD false)))
    (.eq (.var 2) (.add (.var 0) (.mul twoT (.var 1))))))
def runEnv3277(o e F d:A.α):A.Env
  | 0=>o | 1=>e | 2=>F | _=>d
def NumericRun3277(e F d o:A.α):Prop:=
  (o=A.zero∧¬NumericTerminal A P false e F d∧¬NumericTerminal A P true e F d)∨
  (o=oneA A∧NumericTerminal A P false e F d)∨
  (o=twoA A∧NumericTerminal A P true e F d)

include P in
theorem terminalDisjoint3277(e F d:A.α):
    ¬(NumericTerminal A P true e F d∧NumericTerminal A P false e F d):=by
  rintro ⟨ht,hf⟩
  exact Bool.noConfusion (verdictUnique3277 A P e F d d true false ht hf)

include P in
theorem runGraphExact3277(o e F d:A.α):
    feval A (runEnv3277 A o e F d) runGraph3277↔NumericRun3277 A P e F d o:=by
  rw [←feval_expanded A C]
  unfold runGraph3277 NumericRun3277
  change (∃y n,feval E (push n (push y (runEnv3277 A o e F d))) (dand _ _))↔_
  have hm(y n:A.α)(v:Bool):Arithmetic.envT E (push n (push y (runEnv3277 A o e F d))) (runMap3277 v)=
      termInputEnv A (if v then y else n) e F d:=by
    funext j;rcases j with _|_|_|j<;>cases v<;>rfl
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,hm,terminalScanD_eval A P]
  change (∃y n,(BoolRel A y (NumericTerminal A P true e F d)∧BoolRel A n (NumericTerminal A P false e F d))∧
    o=A.add n (A.mul (twoA A) y))↔_
  constructor
  · rintro ⟨y,n,⟨hy,hn⟩,ho⟩
    rcases hy with ⟨hy,rfl⟩|⟨hy,rfl⟩ <;> rcases hn with ⟨hn,rfl⟩|⟨hn,rfl⟩
    · exact False.elim (terminalDisjoint3277 A P e F d ⟨hy,hn⟩)
    · exact Or.inr (Or.inr ⟨by rw [ho,oneA,mul_one A C,zero_add A C],hy⟩)
    · exact Or.inr (Or.inl ⟨by rw [ho,(C).mul0,(C).add0],hn⟩)
    · exact Or.inl ⟨by rw [ho,(C).mul0,(C).add0],hn,hy⟩
  · rintro (⟨rfl,hn,hy⟩|⟨rfl,hn⟩|⟨rfl,hy⟩)
    · refine ⟨A.zero,A.zero,⟨Or.inr ⟨hy,rfl⟩,Or.inr ⟨hn,rfl⟩⟩,?_⟩
      rw [(C).mul0,(C).add0]
    · refine ⟨A.zero,oneA A,⟨Or.inr ⟨fun hy=>terminalDisjoint3277 A P e F d ⟨hy,hn⟩,rfl⟩,Or.inl ⟨hn,rfl⟩⟩,?_⟩
      rw [(C).mul0,(C).add0]
    · refine ⟨oneA A,A.zero,⟨Or.inl ⟨hy,rfl⟩,Or.inr ⟨fun hn=>terminalDisjoint3277 A P e F d ⟨hy,hn⟩,rfl⟩⟩,?_⟩
      rw [oneA,mul_one A C,zero_add A C]

include P in
theorem runGraphLocal3277(ρ:A.Env):
    feval A ρ runGraph3277↔feval A (runEnv3277 A (ρ 0) (ρ 1) (ρ 2) (ρ 3)) runGraph3277:=by
  rw [←feval_expanded A C,←feval_expanded A C]
  unfold runGraph3277
  change (∃y n,feval E (push n (push y ρ)) (dand _ _))↔
    (∃y n,feval E (push n (push y (runEnv3277 A (ρ 0) (ρ 1) (ρ 2) (ρ 3)))) (dand _ _))
  have hm(y n:A.α)(v:Bool):Arithmetic.envT E (push n (push y ρ)) (runMap3277 v)=
      Arithmetic.envT E (push n (push y (runEnv3277 A (ρ 0) (ρ 1) (ρ 2) (ρ 3)))) (runMap3277 v):=by
    funext j;rcases j with _|_|_|j<;>cases v<;>rfl
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,hm]
  rfl

include P in
theorem runGraphTotalUnique3277(e F d:A.α):
    ∃o,feval A (runEnv3277 A o e F d) runGraph3277∧
      ∀o',feval A (runEnv3277 A o' e F d) runGraph3277→ o'=o:=by
  classical
  simp only [runGraphExact3277 A P]
  by_cases hy:NumericTerminal A P true e F d
  · refine ⟨twoA A,Or.inr (Or.inr ⟨rfl,hy⟩),?_⟩
    rintro o (⟨ho,_,hn⟩|⟨ho,hn⟩|⟨ho,_⟩)
    · exact False.elim (hn hy)
    · exact False.elim (terminalDisjoint3277 A P e F d ⟨hy,hn⟩)
    · exact ho
  · by_cases hn:NumericTerminal A P false e F d
    · refine ⟨oneA A,Or.inr (Or.inl ⟨rfl,hn⟩),?_⟩
      rintro o (⟨ho,hno,_⟩|⟨ho,_⟩|⟨ho,hyes⟩)
      · exact False.elim (hno hn)
      · exact ho
      · exact False.elim (hy hyes)
    · refine ⟨A.zero,Or.inl ⟨rfl,hn,hy⟩,?_⟩
      rintro o (⟨ho,_,_⟩|⟨_,hno⟩|⟨_,hyes⟩)
      · exact ho
      · exact False.elim (hn hno)
      · exact False.elim (hy hyes)

include P in
theorem runGraphPhysical3277(o e F d:A.α)(he:NumericValid A P e)(hF:F≠A.zero):
    feval A (runEnv3277 A o e F d) runGraph3277↔PhysicalOutcome3277 A P e F d o:=by
  rw [runGraphExact3277 A P]
  unfold NumericRun3277 PhysicalOutcome3277
  rw [physicalTimeoutExact3277 A P e F d he hF]

#print axioms terminalDisjoint3277
#print axioms runGraphExact3277
#print axioms runGraphLocal3277
#print axioms runGraphTotalUnique3277
#print axioms runGraphPhysical3277
end ATG.PAResearch.L3277
