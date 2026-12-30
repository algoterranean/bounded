import ClauseD3101
import PrefixHitD3101
import ChronoD3101
import LiteralPhaseGraph3101
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def clauseAppMap3109(start L N F:PATerm):TS
  | 0=>start
  | 1=>L
  | 2=>N
  | _=>F
def clauseApp3109(start L N F:PATerm):DFormula:=substF (clauseAppMap3109 start L N F) clauseD3101
include P in
theorem clauseAppExact3109(ρ:A.Env)(start L N F:PATerm):
    feval E ρ (clauseApp3109 start L N F)↔
      ClauseGrammarI M (Arithmetic.teval E ρ L)
      (RawWindowCode M (GlobalRawCode M (Arithmetic.teval E ρ F) (Arithmetic.teval E ρ N))
        (Arithmetic.teval E ρ start) (Arithmetic.teval E ρ L)):=by
  unfold clauseApp3109
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (clauseAppMap3109 start L N F)=
      clauseEnv3101 A (Arithmetic.teval E ρ start) (Arithmetic.teval E ρ L) (Arithmetic.teval E ρ N) (Arithmetic.teval E ρ F):=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [hm,clauseDExact3101 A P]

def literalPhaseAppMap3109(p s h row r0 j a cb lb rs:PATerm):TS
  | 0=>p
  | 1=>s
  | 2=>h
  | 3=>row
  | 4=>r0
  | 5=>j
  | 6=>a
  | 7=>cb
  | 8=>lb
  | _=>rs
def literalPhaseApp3109(p s h row r0 j a cb lb rs:PATerm):DFormula:=
  substF (literalPhaseAppMap3109 p s h row r0 j a cb lb rs) literalPhaseD3101
include P in
theorem literalPhaseAppExact3109(ρ:A.Env)(p s h row r0 j a cb lb rs:PATerm):
    feval E ρ (literalPhaseApp3109 p s h row r0 j a cb lb rs)↔
      literalPhaseRel3101 A P (Arithmetic.teval E ρ p) (Arithmetic.teval E ρ s) (Arithmetic.teval E ρ h)
        (Arithmetic.teval E ρ row) (Arithmetic.teval E ρ r0) (Arithmetic.teval E ρ j) (Arithmetic.teval E ρ a)
        (Arithmetic.teval E ρ cb) (Arithmetic.teval E ρ lb) (Arithmetic.teval E ρ rs):=by
  unfold literalPhaseApp3109
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (literalPhaseAppMap3109 p s h row r0 j a cb lb rs)=
      literalPhaseEnv3101 A (Arithmetic.teval E ρ p) (Arithmetic.teval E ρ s) (Arithmetic.teval E ρ h)
        (Arithmetic.teval E ρ row) (Arithmetic.teval E ρ r0) (Arithmetic.teval E ρ j) (Arithmetic.teval E ρ a)
        (Arithmetic.teval E ρ cb) (Arithmetic.teval E ρ lb) (Arithmetic.teval E ρ rs):=by
    funext i;rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
  rw [hm,literalPhaseExact3101 A P]

#print axioms clauseAppExact3109
#print axioms literalPhaseAppExact3109
end ATG.PAResearch.L2781
