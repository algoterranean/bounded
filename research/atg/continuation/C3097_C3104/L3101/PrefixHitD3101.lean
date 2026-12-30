import RawLiteralD3101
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

-- Literal arithmetic graph of prior actual literal truth. Free
-- [k,x,start,L,N,F]. This is ClausePrefixHit3093, with raw source
-- grammar exactly retained; no externally iterated Boolean array.
def prefixHitD3101:DFormula:=
  .ex (.ex (.ex
    (dand (dlt (.var 2) (.var 3))
      (dand (literalApp3101 (.var 0) (.var 1) (.var 2) (.var 5) (.var 6) (.var 7) (.var 8))
        (iff3101 (bitD (.var 4) (.var 1)) (eqNum3101 (.var 0) 1))))))
def prefixHitEnv3101(k x start L N F:A.α):A.Env:=
  Arithmetic.push k (Arithmetic.push x (Arithmetic.push start (Arithmetic.push L (Arithmetic.push N (fun _=>F)))))
include P in
theorem prefixHitDExact3101(k x start L N F:A.α):
    feval E (prefixHitEnv3101 A k x start L N F) prefixHitD3101↔
      ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x k:=by
  unfold prefixHitD3101 ClausePrefixHit3093
  change (∃i a p,feval E (Arithmetic.push p (Arithmetic.push a (Arithmetic.push i (prefixHitEnv3101 A k x start L N F)))) (dand _ _))↔_
  apply exists_congr;intro i;apply exists_congr;intro a;apply exists_congr;intro p
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,literalAppExact3101 A P]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ (bitD _ _)→feval E _ (eqNum3101 _ _))∧
    (feval E _ (eqNum3101 _ _)→feval E _ (bitD _ _)))↔_
  rw [bitD_internal E H Q,eqNumEval3101 A P,show num M 1=oneA A from zero_add A C _]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

def prefixHitAppMap3101(k x start L N F:PATerm):TS
  | 0=>k
  | 1=>x
  | 2=>start
  | 3=>L
  | 4=>N
  | _=>F
def prefixHitApp3101(k x start L N F:PATerm):DFormula:=
  substF (prefixHitAppMap3101 k x start L N F) prefixHitD3101
include P in
theorem prefixHitAppExact3101(ρ:A.Env)(k x start L N F:PATerm):
    feval E ρ (prefixHitApp3101 k x start L N F)↔
      ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M (Arithmetic.teval E ρ F) (Arithmetic.teval E ρ N))
        (Arithmetic.teval E ρ start) (Arithmetic.teval E ρ L)) (Arithmetic.teval E ρ x) (Arithmetic.teval E ρ k):=by
  unfold prefixHitApp3101
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (prefixHitAppMap3101 k x start L N F)=
      prefixHitEnv3101 A (Arithmetic.teval E ρ k) (Arithmetic.teval E ρ x) (Arithmetic.teval E ρ start)
        (Arithmetic.teval E ρ L) (Arithmetic.teval E ρ N) (Arithmetic.teval E ρ F):=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  rw [hm,prefixHitDExact3101 A P]

#print axioms prefixHitDExact3101
#print axioms prefixHitAppExact3101
end ATG.PAResearch.L2781
