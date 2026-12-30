import ClauseTruth3093
import LiteralChrono3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

def nTerm3101:Nat→PATerm
  | 0=>.zero
  | n+1=>.succ (nTerm3101 n)
def eqNum3101(t:PATerm)(n:Nat):DFormula:=.eq t (nTerm3101 n)
def iff3101(p q:DFormula):DFormula:=dand (.imp p q) (.imp q p)

include P in
theorem nTermEval3101(ρ:A.Env)(n:Nat):Arithmetic.teval E ρ (nTerm3101 n)=num M n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change A.succ (Arithmetic.teval E ρ (nTerm3101 n))=num M (n+1)
               rw [ih,numSucc2973 A P]
include P in
theorem eqNumEval3101(ρ:A.Env)(t:PATerm)(n:Nat):feval E ρ (eqNum3101 t n)↔Arithmetic.teval E ρ t=num M n:=by
  unfold eqNum3101
  change (Arithmetic.teval E ρ t=Arithmetic.teval E ρ (nTerm3101 n))↔_
  rw [nTermEval3101 A P]

-- Literal actual three-bit token formula for historical MCodeBit.
def codeBitD3101(c off:PATerm):DFormula:=
  dor (dand (eqNum3101 off 0) (dor (eqNum3101 c 4) (eqNum3101 c 5)))
    (dor (dand (eqNum3101 off 1) (dor (eqNum3101 c 2) (eqNum3101 c 3)))
      (dand (eqNum3101 off 2) (dor (eqNum3101 c 1) (dor (eqNum3101 c 3) (eqNum3101 c 5)))))
include P in
theorem codeBitDExact3101(ρ:A.Env)(c off:PATerm):
    feval E ρ (codeBitD3101 c off)↔MCodeBit M (Arithmetic.teval E ρ c) (Arithmetic.teval E ρ off):=by
  unfold codeBitD3101 MCodeBit
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,eqNumEval3101 A P,numNV3085 A P]
  rw [show num M 1=oneA A from zero_add A C _]
  rfl

-- Free [c,t,N,F]. The quantifier checks every off<3 exactly as
-- historical RawCodeI (off≤2). No separate six-case external table.
def rawTokenD3101:DFormula:=
  dand (dlt (.var 1) (.var 2))
    (dand (dle (.var 0) (nTerm3101 5))
      (dallBelow (nTerm3101 3)
        (iff3101 (bitD (.var 4) (.add (.mul (nTerm3101 3) (.var 2)) (.var 0)))
          (codeBitD3101 (.var 1) (.var 0)))))
def tokenEnv3101(c t N F:A.α):A.Env:=
  Arithmetic.push c (Arithmetic.push t (Arithmetic.push N (fun _=>F)))
include P in
theorem rawTokenDExact3101(c t N F:A.α):
    feval E (tokenEnv3101 A c t N F) rawTokenD3101↔GlobalRawCode M F N t c:=by
  unfold rawTokenD3101 GlobalRawCode RawCodeI
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,Arithmetic.dallBelow_eval E H,nTermEval3101 A P,nTermEval3101 A P]
  change (ltP A t N∧leP A c (num M 5)∧∀off,ltP A off (num M 3)→
      feval E (Arithmetic.push off (tokenEnv3101 A c t N F)) (iff3101 _ _))↔_
  rw [strictPA3085 A P,numNV3085 A P]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  have hex(off:A.α):
      feval E (Arithmetic.push off (tokenEnv3101 A c t N F)) (iff3101
        (bitD (.var 4) (.add (.mul (nTerm3101 3) (.var 2)) (.var 0)))
          (codeBitD3101 (.var 1) (.var 0)))↔
      ((M).bit (A.add (A.mul (num M 3) t) off) F↔MCodeBit M c off):=by
    unfold iff3101
    rw [Arithmetic.dand_eval]
    change ((feval E _ (bitD _ _)→feval E _ (codeBitD3101 _ _))∧
             (feval E _ (codeBitD3101 _ _)→feval E _ (bitD _ _)))↔_
    rw [bitD_internal E H Q,codeBitDExact3101 A P]
    change (((M).bit (A.add (A.mul (Arithmetic.teval E _ (nTerm3101 3)) t) off) F→MCodeBit M c off)∧
      (MCodeBit M c off→(M).bit (A.add (A.mul (Arithmetic.teval E _ (nTerm3101 3)) t) off) F))↔_
    rw [nTermEval3101 A P]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  constructor
  · intro h off hoff
    exact (hex off).mp (h off (by rw [numSucc2973 A P 2];exact (lt_succ_le A C _ _).mpr (by simpa only [numNV3085 A P] using hoff)))
  · intro h off hoff
    apply (hex off).mpr
    have hle:leP A off (num M 2):=(lt_succ_le A C _ _).mp (by rw [←numSucc2973 A P 2];exact hoff)
    exact h off (by simpa only [numNV3085 A P] using hle)

#print axioms nTermEval3101
#print axioms codeBitDExact3101
#print axioms rawTokenDExact3101
end ATG.PAResearch.L2781
