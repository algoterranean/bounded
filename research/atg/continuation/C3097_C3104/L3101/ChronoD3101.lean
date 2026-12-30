import RawTokenD3101
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Free [physicalTime,tokenIndex,betaU,betaV]. This is the exact
-- L3093 chronology, represented by a literal beta retrieval and
-- addition, not a recursion or uninterpreted function symbol.
def chronoD3101:DFormula:=
  .ex (dand (dbeta (.var 3) (.var 4) (.var 2) (.var 0))
    (.eq (.var 1) (.add (.mul (nTerm3101 3) (.var 2)) (.var 0))))
def chronoEnv3101(r t u v:A.α):A.Env:=
  Arithmetic.push r (Arithmetic.push t (Arithmetic.push u (fun _=>v)))
include P in
theorem chronoDExact3101(r t u v:A.α):
    feval E (chronoEnv3101 A r t u v) chronoD3101↔r=parserTime3093 A P u v t:=by
  unfold chronoD3101 parserTime3093
  change (∃k,feval E (Arithmetic.push k (chronoEnv3101 A r t u v)) (dand _ _))↔_
  constructor
  · rintro ⟨k,hk⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at hk
    obtain ⟨he,hk⟩:=hk
    change k=beta E u v t at he
    change r=A.add (A.mul (Arithmetic.teval E _ (nTerm3101 3)) t) k at hk
    rw [nTermEval3101 A P,he] at hk
    exact hk
  · intro he
    refine ⟨beta E u v t,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H]
    refine ⟨rfl,?_⟩
    change r=A.add (A.mul (Arithmetic.teval E _ (nTerm3101 3)) t) (beta E u v t)
    rw [nTermEval3101 A P]
    exact he
def chronoAppMap3101(r t u v:PATerm):TS
  | 0=>r
  | 1=>t
  | 2=>u
  | _=>v
def chronoApp3101(r t u v:PATerm):DFormula:=substF (chronoAppMap3101 r t u v) chronoD3101
include P in
theorem chronoAppExact3101(ρ:A.Env)(r t u v:PATerm):
    feval E ρ (chronoApp3101 r t u v)↔
      Arithmetic.teval E ρ r=parserTime3093 A P (Arithmetic.teval E ρ u) (Arithmetic.teval E ρ v) (Arithmetic.teval E ρ t):=by
  unfold chronoApp3101
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (chronoAppMap3101 r t u v)=chronoEnv3101 A (Arithmetic.teval E ρ r)
      (Arithmetic.teval E ρ t) (Arithmetic.teval E ρ u) (Arithmetic.teval E ρ v):=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [hm,chronoDExact3101 A P]

#print axioms chronoDExact3101
#print axioms chronoAppExact3101
end ATG.PAResearch.L2781
