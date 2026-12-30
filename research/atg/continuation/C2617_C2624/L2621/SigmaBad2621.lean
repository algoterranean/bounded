import SigmaChecker2621
import BadGraph2581
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 2000000

def sigma_rawCheck : Sigma rawCheckD :=sigma_checkerGraph _ _ _
def sigma_terminalCheck (v:Bool):Sigma (terminalCheckD v):=sigma_checkerGraph _ _ _
def sigma_markCheck : Sigma markCheckD :=sigma_checkerGraph _ _ _

def sigma_rawScanChild : Sigma rawScanChild :=sigma_subst _ sigma_rawCheck
def sigma_satScan : Sigma satScanD :=
  sigma_ex (sigma_ex (sigma_and (sigma_and (sigma_len _ _) (sigma_powAt _ _ _))
    (sigma_subst _ (sigma_scanGraph sigma_rawScanChild))))

def sigma_scanAt {f:DFormula} (hf:Sigma f) (o count:PATerm) (params:TS):Sigma (scanAt f o count params):=
  sigma_subst _ (sigma_scanGraph hf)

def sigma_termScanChild (v:Bool):Sigma (termScanChild v):=sigma_subst _ (sigma_terminalCheck v)
def sigma_scanZ (v:Bool):Sigma (scanZ v):=sigma_scanAt (sigma_termScanChild v) _ _ _
def sigma_scanT (v:Bool):Sigma (scanT v):=sigma_scanAt (sigma_scanZ v) _ _ _
def sigma_scanB (v:Bool):Sigma (scanB v):=sigma_scanAt (sigma_scanT v) _ _ _
def sigma_scanQ (v:Bool):Sigma (scanQ v):=sigma_scanAt (sigma_scanB v) _ _ _

def sigma_nonzeroTerminal (v:Bool):Sigma (nonzeroTerminalD v):=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_and (sigma_len _ _) (sigma_len _ _))
      (sigma_and (sigma_powAt _ _ _) (sigma_and (sbEq _ _) (sigma_powAt _ _ _))))
    (sigma_subst _ (sigma_scanQ v)))))))

def sigma_terminalScan (v:Bool):Sigma (terminalScanD v):=
  sigma_or (sigma_and (sbEq _ _) (sbEq _ _))
    (sigma_and (sigma_of_bounded (.neg (.eq _ _))) (sigma_nonzeroTerminal v))

def bounded_bit1 (i:Nat):Bounded (bitD1 i):=.eq _ _

def sigma_bad : Sigma badD :=
  sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_and (sigma_subst _ sigma_markCheck) (sigma_subst _ sigma_satScan))
      (sigma_and (sigma_subst _ (sigma_terminalScan true)) (sigma_subst _ (sigma_terminalScan false))))
    (sigma_bool_bounded _ (.and (bounded_bit1 _)
      (.neg (.or (.and (bounded_bit1 _) (bounded_bit1 _))
        (.and (bounded_bit1 _) (.neg (bounded_bit1 _)))))))))))

-- The actual historical deterministic Bad Boolean graph has a literal
-- existential-bounded matrix normalization in every genuine PA model.
theorem actual_bad_sigma1 (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env):
    feval A ρ badD↔∃w,feval A (Arithmetic.push w ρ) sigma_bad.matrix :=
  sigma_bad.exact A P ρ

#print axioms sigma_satScan
#print axioms sigma_terminalScan
#print axioms sigma_bad
#print axioms actual_bad_sigma1
end ATG.PAResearch.L2621
