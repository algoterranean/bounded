import RawVal3331
import RawSatBridge3205
import RawTokenD3101
namespace ATG.PAResearch.Z3331
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval teval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P

-- c,j,n,pol
def unitD3331:DFormula :=
  dor (dand (.eq (.var 1) .zero) (.eq (.var 0) .zero))
  (dor (.ex (dand (.eq (.var 2) (.add (.succ .zero) (.var 0)))
    (dor
      (dand (.eq (.var 0) .zero)
       (dor (dand (.eq (.var 4) (.succ .zero)) (eqNum3101 (.var 1) 2))
            (dand (.eq (.var 4) .zero) (eqNum3101 (.var 1) 3))))
      (dor (dand (dle (.succ .zero) (.var 0))
             (dand (dle (.var 0) (.succ (.var 3))) (eqNum3101 (.var 1) 4)))
           (dand (.eq (.var 0) (.add (.var 3) (nTerm3101 2))) (eqNum3101 (.var 1) 5))))))
    (dand (.eq (.var 1) (.add (.var 2) (nTerm3101 4))) (.eq (.var 0) (.succ .zero))))

def unitEnv3331(c j n pol:A.α):A.Env:=Arithmetic.push c (Arithmetic.push j (Arithmetic.push n (fun _=>pol)))

include P in
theorem unitD_exact3331(c j n pol:A.α):
    feval E (unitEnv3331 A c j n pol) unitD3331↔SignedUnit3331 M n pol j c:=by
  unfold unitD3331 SignedUnit3331 MLitAt
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,
    eqNumEval3101 A P, Arithmetic.feval, Arithmetic.teval,unitEnv3331,Arithmetic.push,
    numNV3085 A P,actual_suc A P,nTermEval3101 A P]
  rfl

-- c,t,N,V,n,pol. New token branch supplies the literal offset k.
def unitMap3331:TS
  | 0=>.var 1 | 1=>.var 0 | 2=>.var 5 | _=>.var 6

def streamD3331:DFormula:=
  dor rawTokenD3101 (.ex (dand (.eq (.var 2) (.add (.var 3) (.var 0)))
    (substF unitMap3331 unitD3331)))

def streamEnv3331(c t N V n pol:A.α):A.Env:=
  Arithmetic.push c (Arithmetic.push t (Arithmetic.push N (Arithmetic.push V (Arithmetic.push n (fun _=>pol)))))

-- rawTokenD3101 accesses only 4 slots; explicit substitution avoids
-- relying on extensional env differences in unused positions.
def oldMap3331:TS
  | 0=>.var 0 | 1=>.var 1 | 2=>.var 2 | _=>.var 3
def streamExactD3331:DFormula:=
  dor (substF oldMap3331 rawTokenD3101)
    (.ex (dand (.eq (.var 2) (.add (.var 3) (.var 0)))
    (substF unitMap3331 unitD3331)))

include P in
theorem streamD_exact3331(c t N V n pol:A.α):
    feval E (streamEnv3331 A c t N V n pol) streamExactD3331↔
    appendStream3331 (GlobalRawCode M V N) (SignedUnit3331 M n pol) N t c:=by
  unfold streamExactD3331 appendStream3331
  rw [Arithmetic.dor_eval,Arithmetic.substF_eval]
  have h0:Arithmetic.envT E (streamEnv3331 A c t N V n pol) oldMap3331=tokenEnv3101 A c t N V:=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [h0,rawTokenDExact3101 A P]
  apply or_congr Iff.rfl
  change (∃k,feval E (Arithmetic.push k (streamEnv3331 A c t N V n pol)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval]
  have hu(k:A.α):Arithmetic.envT E (Arithmetic.push k (streamEnv3331 A c t N V n pol)) unitMap3331=unitEnv3331 A c k n pol:=by
    funext i;rcases i with _|_|_|i <;> rfl
  simp only [hu,unitD_exact3331 A P]
  rfl

#print axioms unitD_exact3331
#print axioms streamD_exact3331
end ATG.PAResearch.Z3331
