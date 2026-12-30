import ArenaRows2601
namespace ATG.PAResearch.R2609
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585 ATG.PAResearch.R2601
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def natArgs (w b u x r:PATerm):TS
| 0 => w| 1 => b| 2 => u| 3 => x| _ => r

def natAt (w b u x r:PATerm):DFormula:=substF (natArgs w b u x r) natFieldD

theorem natAt_eval (ρ:A.Env)(w b u x r:PATerm):
    feval E ρ (natAt w b u x r)↔
      NatField A P (teval E ρ w) (teval E ρ b) (teval E ρ u) (teval E ρ x) (teval E ρ r):=by
  unfold natAt
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (natArgs w b u x r)=
    natEnv A (teval E ρ w) (teval E ρ b) (teval E ρ u) (teval E ρ x) (teval E ρ r):=by
    funext j;rcases j with _|_|_|_|j <;> rfl
  rw [hm,natFieldD_eval A P]

def codeD (op:PATerm)(n:Nat):DFormula := .eq op (numT n)
def binaryD (op:PATerm):DFormula :=
  dor (codeD op 4) (dor (codeD op 5) (dor (codeD op 6) (codeD op 7)))

-- Free w0,b1,i2,u3,r4,op5,l6,rr7,v8.
-- Bind cursor p after op. Then arity-specific actual fields.
def constD : DFormula :=
  dand (dor (codeD (.var 6) 0) (codeD (.var 6) 1))
    (dand (.eq (.var 7) .zero) (dand (.eq (.var 8) .zero)
      (dand (.eq (.var 9) .zero) (.eq (.var 5) (.var 0)))))

def varD : DFormula :=
  dand (codeD (.var 6) 2)
    (dand (natAt (.var 1) (.var 2) (.var 0) (.var 9) (.var 5))
      (dand (.neg (.eq (.var 9) .zero))
        (dand (.eq (.var 7) .zero) (.eq (.var 8) .zero))))

def negD : DFormula :=
  dand (codeD (.var 6) 3)
    (.ex (dand (natAt (.var 2) (.var 3) (.var 1) (.var 0) (.var 6))
      (dand (dlt (.var 0) (.var 4))
        (dand (.eq (.var 8) (.succ (.var 0)))
          (dand (.eq (.var 9) .zero) (.eq (.var 10) .zero))))))

def binD : DFormula :=
  dand (binaryD (.var 6))
    (.ex (.ex (.ex
      (dand (natAt (.var 4) (.var 5) (.var 3) (.var 1) (.var 2))
        (dand (natAt (.var 4) (.var 5) (.var 2) (.var 0) (.var 8))
          (dand (dlt (.var 1) (.var 6))
            (dand (dlt (.var 0) (.var 6))
              (dand (.eq (.var 10) (.succ (.var 1)))
                (dand (.eq (.var 11) (.succ (.var 0))) (.eq (.var 12) .zero))))))))))

def arenaRowD : DFormula :=
  .ex (dand (natAt (.var 1) (.var 2) (.var 4) (.var 6) (.var 0))
       (dor constD (dor varD (dor negD binD))))

def rowEnv (w b i u r op l rr v:A.α):A.Env
| 0 => w| 1 => b| 2 => i| 3 => u| 4 => r| 5 => op| 6 => l| 7 => rr| _ => v

theorem binaryD_eval (ρ:A.Env)(op:PATerm):
    feval E ρ (binaryD op)↔
      (teval E ρ op=numA A 4∨teval E ρ op=numA A 5∨
       teval E ρ op=numA A 6∨teval E ρ op=numA A 7):=by
  unfold binaryD codeD
  simp only [Arithmetic.dor_eval,Arithmetic.feval,numT_eval A P]

theorem arenaRowD_eval (w b i u r op l rr v:A.α):
    feval E (rowEnv A w b i u r op l rr v) arenaRowD↔ArenaRow A P w b i u r op l rr v:=by
  unfold arenaRowD ArenaRow
  change (∃p,feval E (push p _) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,natAt_eval A P,Arithmetic.dor_eval]
  have hc(p:A.α):feval E (push p (rowEnv A w b i u r op l rr v)) constD↔
    ((op=numA A 0∨op=numA A 1)∧l=A.zero∧rr=A.zero∧v=A.zero∧r=p):=by
    unfold constD codeD
    simp only [Arithmetic.dand_eval,Arithmetic.dor_eval,Arithmetic.feval,numT_eval A P]
    rfl
  have hv(p:A.α):feval E (push p (rowEnv A w b i u r op l rr v)) varD↔
    (op=numA A 2∧NatField A P w b p v r∧v≠A.zero∧l=A.zero∧rr=A.zero):=by
    unfold varD codeD
    simp only [Arithmetic.dand_eval,natAt_eval A P,Arithmetic.feval,numT_eval A P]
    rfl
  have hn(p:A.α):feval E (push p (rowEnv A w b i u r op l rr v)) negD↔
    (op=numA A 3∧∃j,NatField A P w b p j r∧ltP A j i∧l=A.succ j∧rr=A.zero∧v=A.zero):=by
    unfold negD codeD
    rw [Arithmetic.dand_eval]
    change (_∧∃j,feval E _ (dand _ _))↔_
    simp only [Arithmetic.dand_eval,natAt_eval A P,Arithmetic.dlt_eval E H,Arithmetic.feval,numT_eval A P]
    rfl
  have hb(p:A.α):feval E (push p (rowEnv A w b i u r op l rr v)) binD↔
    ((op=numA A 4∨op=numA A 5∨op=numA A 6∨op=numA A 7)∧
      ∃q j k,NatField A P w b p j q∧NatField A P w b q k r∧
        ltP A j i∧ltP A k i∧l=A.succ j∧rr=A.succ k∧v=A.zero):=by
    unfold binD
    rw [Arithmetic.dand_eval,binaryD_eval A P]
    change (_∧∃q j k,feval E _ (dand _ _))↔_
    simp only [Arithmetic.dand_eval,natAt_eval A P,Arithmetic.dlt_eval E H,Arithmetic.feval]
    rfl
  simp only [hc,hv,hn,hb]
  rfl

#print axioms natAt_eval
#print axioms arenaRowD_eval
end ATG.PAResearch.R2609
