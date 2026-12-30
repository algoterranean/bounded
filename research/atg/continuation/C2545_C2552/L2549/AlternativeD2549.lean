import NamedEquiv2549
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "M" => actual_PA_words A P

-- Literal independent arithmetic exponent graph, free variables d,b,y.
def powGraphD : DFormula :=
  .ex (.ex (dand (dand (dbeta (.var 1) (.var 0) .zero (.succ .zero))
    (dallBelow (.var 2) (.ex (.ex
      (dand (dand (dbeta (.var 4) (.var 3) (.var 2) (.var 1))
                  (dbeta (.var 4) (.var 3) (.succ (.var 2)) (.var 0)))
            (.eq (.var 0) (.mul (.var 6) (.var 1))))))))
    (dbeta (.var 1) (.var 0) (.var 2) (.var 4))))

def powAt (b d y:PATerm) : DFormula := substF (args3 d b y) powGraphD

theorem powGraphD_eval (ρ:A.Env) :
    feval E ρ powGraphD ↔ PowGraph A P (ρ 1) (ρ 0) (ρ 2) := by
  unfold powGraphD PowGraph PowSeq
  change (∃a c,feval E (Arithmetic.push c (Arithmetic.push a ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dallBelow_eval E H]
  constructor
  · rintro ⟨a,c,⟨h0,h⟩,he⟩
    refine ⟨a,c,⟨h0.symm,?_⟩,he.symm⟩
    intro i hi
    obtain ⟨u,v,hv⟩:=h i hi
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H] at hv
    have hu : u=beta E a c i := hv.1.1
    have hv':v=beta E a c (A.succ i):=hv.1.2
    have hh:v=A.mul (ρ 1) u:=hv.2
    rw [←hv',hh,hu]
  · rintro ⟨a,c,⟨h0,h⟩,he⟩
    refine ⟨a,c,⟨h0.symm,?_⟩,he.symm⟩
    intro i hi
    refine ⟨beta E a c i,beta E a c (A.succ i),?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dbeta_eval E H]
    exact ⟨⟨rfl,rfl⟩,h i hi⟩

theorem powAt_eval (ρ:A.Env) (b d y:PATerm) :
    feval A ρ (powAt b d y) ↔ PowGraph A P
      (Arithmetic.teval A ρ b) (Arithmetic.teval A ρ d) (Arithmetic.teval A ρ y) := by
  rw [←feval_expanded A C0,powAt,Arithmetic.substF_eval,powGraphD_eval A P]
  simp only [Arithmetic.envT,args3,expanded_teval A P]

-- Context free z0,a1,d2, then bind t,q,b,n,Z as actual old firstRecord.
def recordNum : TS
  | 0=>.var 3
  | 1=>.var 2
  | 2=>.var 1
  | _=>.var 4

def recordStr : TS
  | 0=>.var 6
  | 1=>.var 0
  | _=>.var 5

def altTerminalD (v:Bool) : DFormula :=
  .ex (.ex (.ex (.ex (.ex
    (dand (fullD recordNum recordStr (.bounded (PaperI.TerminalFormula.firstRecord v)))
      (.ex (dand (powAt (.add (.var 2) twoT) (.var 8) (.var 0))
                  (dle (.var 5) (.var 0)))))))))

theorem altTerminalD_eval (ρ:A.Env) (v:Bool) :
    feval A ρ (altTerminalD v) ↔ PowerTerminal A P v (ρ 1) (ρ 0) (ρ 2) := by
  unfold altTerminalD PowerTerminal
  change (∃t q b n Z,feval A
    (Arithmetic.push Z (Arithmetic.push n (Arithmetic.push b (Arithmetic.push q (Arithmetic.push t ρ))))) (dand _ _))↔_
  constructor <;> rintro ⟨t,q,b,n,Z,h⟩ <;> refine ⟨t,q,b,n,Z,?_⟩
  all_goals
    let σ:=Arithmetic.push Z (Arithmetic.push n (Arithmetic.push b (Arithmetic.push q (Arithmetic.push t ρ))))
    have hn:Arithmetic.envT A σ recordNum=terminalNums M q b n t := by
      funext i; rcases i with _|_|_|i <;> rfl
    have hs:Arithmetic.envT A σ recordStr=terminalStrings M (ρ 1) (ρ 0) Z := by
      funext i; rcases i with _|_|i <;> rfl
    have he:feval A σ
      (fullD recordNum recordStr (.bounded (PaperI.TerminalFormula.firstRecord v))) ↔
      Eval M (terminalNums M q b n t) (terminalStrings M (ρ 1) (ρ 0) Z) (PaperI.TerminalFormula.firstRecord v) := by
      rw [actual_full_PA_model A P,hn,hs]; rfl
    have hp:feval A σ (.ex (dand (powAt (.add (.var 2) twoT) (.var 8) (.var 0))
                  (dle (.var 5) (.var 0)))) ↔ ∃y,PowGraph A P (A.add n (twoA A)) (ρ 2) y ∧ leP A t y := by
      change (∃y,feval A (Arithmetic.push y σ) (dand _ _))↔_
      simp only [Arithmetic.dand_eval,powAt_eval A P,dle_eval_pure]
      rfl
    first | rw [Arithmetic.dand_eval,he,hp] at h; exact h | rw [Arithmetic.dand_eval,he,hp]; exact h

def altSatD : DFormula := fullD (fun _=>.zero) (fun _=>.var 0) ordinaryRawSatFull
def altValidD : DFormula := fullD (fun _=>.zero) (fun _=>.var 1) validDecCodeFull

theorem altSatD_eval (ρ:A.Env) :
    feval A ρ altSatD ↔ OrdinarySatI M (ρ 0) := by
  unfold altSatD
  rw [actual_full_PA_model A P,ordinaryRawSatFull_sem]
  rfl

theorem altValidD_eval (ρ:A.Env) :
    feval A ρ altValidD ↔ ValidDecCodeI M (ρ 1) := by
  unfold altValidD
  rw [actual_full_PA_model A P,validDecCodeFull_semI]
  rfl

-- Pure PA alternative of actual PA_TDec, with independently expressed
-- primitive recursive clock bound; no packed historical clock witness.
def swapAD : TS
  | 0=>.var 0
  | 1=>.var 2
  | 2=>.var 1
  | i=>.var i

def PA_PowerTDec : DFormula :=
  .ex (.ex (dand (dand (dle (.succ .zero) (.var 0)) altValidD)
    (.all (.imp (.neg (.eq (.var 0) .zero))
      (dor (dand (substF swapAD (altTerminalD true)) altSatD)
           (dand (substF swapAD (altTerminalD false)) (.neg altSatD)))))))

include P in
theorem actual_PA_power_sentence_iff (ρ:A.Env) :
    feval A ρ PA_TDec ↔ feval A ρ PA_PowerTDec := by
  rw [actual_named_PA_exponent_iff A P]
  unfold PA_PowerTDec
  change _↔(∃a d,feval A (Arithmetic.push d (Arithmetic.push a ρ)) (dand _ _))
  simp only [Arithmetic.dand_eval,dle_eval_pure,altValidD_eval A P]
  constructor
  · rintro ⟨a,d,hd,ha,hD⟩
    refine ⟨a,d,⟨hd,ha⟩,?_⟩
    intro z hz
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.substF_eval,altTerminalD_eval A P,altTerminalD_eval A P,
      altSatD_eval A P]
    change _∨(_∧¬feval A (Arithmetic.push z (Arithmetic.push d (Arithmetic.push a ρ))) altSatD)
    rw [altSatD_eval A P]
    exact hD z hz
  · rintro ⟨a,d,⟨hd,ha⟩,h⟩
    refine ⟨a,d,hd,ha,?_⟩
    intro z hz
    have h' := h z hz
    rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.substF_eval,Arithmetic.substF_eval,altTerminalD_eval A P,altTerminalD_eval A P,
      altSatD_eval A P] at h'
    change _∨(_∧¬feval A (Arithmetic.push z (Arithmetic.push d (Arithmetic.push a ρ))) altSatD) at h'
    rw [altSatD_eval A P] at h'
    exact h'

#print axioms powGraphD_eval
#print axioms powAt_eval
#print axioms altTerminalD_eval
#print axioms actual_PA_power_sentence_iff
end ATG.PAResearch.L2549
