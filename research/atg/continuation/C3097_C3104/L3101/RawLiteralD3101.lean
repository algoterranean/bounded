import RawTokenD3101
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

def tokenAppMap3101(c t N F:PATerm):TS
  | 0=>c
  | 1=>t
  | 2=>N
  | _=>F
def rawTokenApp3101(c t N F:PATerm):DFormula:=substF (tokenAppMap3101 c t N F) rawTokenD3101

include P in
theorem rawTokenAppExact3101(ρ:A.Env)(c t N F:PATerm):
    feval E ρ (rawTokenApp3101 c t N F)↔
      GlobalRawCode M (Arithmetic.teval E ρ F) (Arithmetic.teval E ρ N) (Arithmetic.teval E ρ t) (Arithmetic.teval E ρ c):=by
  unfold rawTokenApp3101
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ (tokenAppMap3101 c t N F)=tokenEnv3101 A (Arithmetic.teval E ρ c) (Arithmetic.teval E ρ t) (Arithmetic.teval E ρ N) (Arithmetic.teval E ρ F):=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [he,rawTokenDExact3101 A P]

def windowApp3101(c j start L N F:PATerm):DFormula:=
  dand (dlt j L) (rawTokenApp3101 c (.add start j) N F)
include P in
theorem windowAppExact3101(ρ:A.Env)(c j start L N F:PATerm):
    feval E ρ (windowApp3101 c j start L N F)↔
      RawWindowCode M (GlobalRawCode M (Arithmetic.teval E ρ F) (Arithmetic.teval E ρ N))
        (Arithmetic.teval E ρ start) (Arithmetic.teval E ρ L) (Arithmetic.teval E ρ j) (Arithmetic.teval E ρ c):=by
  unfold windowApp3101 RawWindowCode
  rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,rawTokenAppExact3101 A P,strictPA3085 A P]
  rfl

-- Free [pol,a,i,start,L,N,F], exactly original RawLiteralI.
-- All intervening strokes checked with internal offset in [1,a+1].
def literalD3101:DFormula:=
  dand (dor (dand (eqNum3101 (.var 0) 0) (windowApp3101 (nTerm3101 3) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)))
            (dand (eqNum3101 (.var 0) 1) (windowApp3101 (nTerm3101 2) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))))
    (dand (windowApp3101 (nTerm3101 5) (.add (.var 2) (.add (.var 1) (nTerm3101 2))) (.var 3) (.var 4) (.var 5) (.var 6))
      (dallBelow (.succ (.succ (.var 1)))
        (.imp (dle (nTerm3101 1) (.var 0))
          (windowApp3101 (nTerm3101 4) (.add (.var 3) (.var 0)) (.var 4) (.var 5) (.var 6) (.var 7)))))
def literalEnv3101(pol a i start L N F:A.α):A.Env:=
  Arithmetic.push pol (Arithmetic.push a (Arithmetic.push i (Arithmetic.push start (Arithmetic.push L (Arithmetic.push N (fun _=>F))))))
include P in
theorem literalDExact3101(pol a i start L N F:A.α):
    feval E (literalEnv3101 A pol a i start L N F) literalD3101↔RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol:=by
  unfold literalD3101 RawLiteralI
  simp only [Arithmetic.dand_eval,Arithmetic.dor_eval,eqNumEval3101 A P,windowAppExact3101 A P,nTermEval3101 A P,Arithmetic.dallBelow_eval E H]
  have he2:A.succ (A.succ A.zero)=num M 2:=(numTwo2965 A P).symm
  have hs(off:A.α):
    feval E (Arithmetic.push off (literalEnv3101 A pol a i start L N F))
      (.imp (dle (nTerm3101 1) (.var 0))
        (windowApp3101 (nTerm3101 4) (.add (.var 3) (.var 0)) (.var 4) (.var 5) (.var 6) (.var 7)))↔
      ((M).le ((M).one) off→RawWindowCode M (GlobalRawCode M F N) start L (A.add i off) (nv M 4)):=by
    change (feval E _ (dle _ _)→feval E _ (windowApp3101 _ _ _ _ _ _))↔_
    rw [Arithmetic.dle_eval E H,nTermEval3101 A P,windowAppExact3101 A P,nTermEval3101 A P,numNV3085 A P]
    rw [show num M 1=oneA A from zero_add A C _]
    rfl
  change ((pol=num M 0∧RawWindowCode M (GlobalRawCode M F N) start L i (num M 3))∨
    (pol=num M 1∧RawWindowCode M (GlobalRawCode M F N) start L i (num M 2)))∧
    (RawWindowCode M (GlobalRawCode M F N) start L (A.add i (A.add a (A.succ (A.succ A.zero)))) (num M 5)∧
      ∀off,ltP A off (A.succ (A.succ a))→
        feval E (Arithmetic.push off (literalEnv3101 A pol a i start L N F))
          (.imp (dle (nTerm3101 1) (.var 0))
            (windowApp3101 (nTerm3101 4) (.add (.var 3) (.var 0)) (.var 4) (.var 5) (.var 6) (.var 7))))↔_
  rw [he2]
  simp only [hs,numNV3085 A P,show num M 1=oneA A from zero_add A C _]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · intro h off hlo hhi
    have hu:leP A off (A.succ a):=by rw [←scEq3005 A P];exact hhi
    exact h off ((lt_succ_le A C _ _).mpr hu) hlo
  · intro h off hoff hlo
    exact h off hlo (by rw [show suc M a=A.succ a from scEq3005 A P a];exact (lt_succ_le A C _ _).mp hoff)

def literalAppMap3101(pol a i start L N F:PATerm):TS
  | 0=>pol
  | 1=>a
  | 2=>i
  | 3=>start
  | 4=>L
  | 5=>N
  | _=>F
def literalApp3101(pol a i start L N F:PATerm):DFormula:=
  substF (literalAppMap3101 pol a i start L N F) literalD3101
include P in
theorem literalAppExact3101(ρ:A.Env)(pol a i start L N F:PATerm):
    feval E ρ (literalApp3101 pol a i start L N F)↔
      RawLiteralI M (RawWindowCode M (GlobalRawCode M (Arithmetic.teval E ρ F) (Arithmetic.teval E ρ N))
        (Arithmetic.teval E ρ start) (Arithmetic.teval E ρ L)) (Arithmetic.teval E ρ i) (Arithmetic.teval E ρ a) (Arithmetic.teval E ρ pol):=by
  unfold literalApp3101
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (literalAppMap3101 pol a i start L N F)=
      literalEnv3101 A (Arithmetic.teval E ρ pol) (Arithmetic.teval E ρ a) (Arithmetic.teval E ρ i) (Arithmetic.teval E ρ start)
        (Arithmetic.teval E ρ L) (Arithmetic.teval E ρ N) (Arithmetic.teval E ρ F):=by
    funext j;rcases j with _|_|_|_|_|_|j <;> rfl
  rw [hm,literalDExact3101 A P]

#print axioms rawTokenAppExact3101
#print axioms windowAppExact3101
#print axioms literalDExact3101
#print axioms literalAppExact3101
end ATG.PAResearch.L2781
