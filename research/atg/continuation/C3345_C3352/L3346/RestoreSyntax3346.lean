import PhysicalGrowth3338
import PackedRowsOps3245
import RawTokenD3101
namespace ATG.PAResearch.L3346
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3338
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P

-- Literal physical tape-4 row address terms, following actual layout.
def headerT3346(q n:PATerm):PATerm:=.add (.add q (nTerm3101 2)) (.add n (nTerm3101 2))
def cellsT3346(q n T:PATerm):PATerm:=.add (headerT3346 q n) (.mul (nTerm3101 5) (.add T (nTerm3101 1)))
def baseT3346(q b n T i:PATerm):PATerm:=
  .add (.mul (.add q (nTerm3101 2)) b)
    (.mul i (.add (.add (cellsT3346 q n T) (.mul (nTerm3101 10) (.add T (nTerm3101 1)))) .zero))
def headT3346(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (headerT3346 q n) (.add (.mul (nTerm3101 4) (.add T (nTerm3101 1))) p))
def cellT3346(q b n T i p:PATerm):PATerm:=
  .add (baseT3346 q b n T i)
    (.add (cellsT3346 q n T) (.mul (nTerm3101 2) (.add (.mul (nTerm3101 4) (.add T (nTerm3101 1))) p)))
theorem headTExact3346(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (headT3346 q b n T i p)=headAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (num M 4) (teval E ρ p):=by
  simp only [headT3346,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  -- numeral 1 as native addition 0+1 equals native one
  unfold headAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
theorem cellTExact3346(ρ:A.Env)(q b n T i p:PATerm):
    teval E ρ (cellT3346 q b n T i p)=cellAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (num M 4) (teval E ρ p):=by
  simp only [cellT3346,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold cellAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

def oneBitsD3346(W pos:PATerm):DFormula:=dand (.neg (bitD W pos)) (bitD W (.add pos (nTerm3101 1)))
def twoBitsD3346(W pos:PATerm):DFormula:=dand (bitD W pos) (.neg (bitD W (.add pos (nTerm3101 1))))
theorem oneBitsExact3346(ρ:A.Env)(W pos:PATerm):
    feval E ρ (oneBitsD3346 W pos)↔
      (¬(M).bit (teval E ρ pos) (teval E ρ W))∧(M).bit (sc M (teval E ρ pos)) (teval E ρ W):=by
  unfold oneBitsD3346
  rw [Arithmetic.dand_eval]
  change ((¬feval E ρ (bitD W pos))∧feval E ρ (bitD W (.add pos (nTerm3101 1))))↔_
  rw [bitD_internal E H Q,bitD_internal E H Q]
  simp only [Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _]
  rfl
theorem twoBitsExact3346(ρ:A.Env)(W pos:PATerm):
    feval E ρ (twoBitsD3346 W pos)↔
      (M).bit (teval E ρ pos) (teval E ρ W)∧¬(M).bit (sc M (teval E ρ pos)) (teval E ρ W):=by
  unfold twoBitsD3346
  rw [Arithmetic.dand_eval]
  change (feval E ρ (bitD W pos)∧¬feval E ρ (bitD W (.add pos (nTerm3101 1))))↔_
  rw [bitD_internal E H Q,bitD_internal E H Q]
  simp only [Arithmetic.teval,nTermEval3101 A P,sc]
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

-- free [k,s,q,b,n,T,start,W]. Restored k slots, head next,
-- both old sentinels2 preserved; actual physical row start+k.
def stateT3346(q b n T i z:PATerm):PATerm:=.add (baseT3346 q b n T i) z
theorem stateTExact3346(ρ:A.Env)(q b n T i z:PATerm):
    teval E ρ (stateT3346 q b n T i z)=stateAtI M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ z):=by
  simp only [stateT3346,baseT3346,cellsT3346,headerT3346,Arithmetic.teval,nTermEval3101 A P]
  unfold stateAtI rowBaseI rowSizeI sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

def visitedD3346:DFormula:=.all (.imp (dlt (.var 0) (.var 1))
      (oneBitsD3346 (.var 8) (cellT3346 (.var 3) (.var 4) (.var 5) (.var 6)
        (.add (.var 7) (.var 1)) (.succ (.var 0)))))
def unvisitedD3346:DFormula:=.all (.imp (dand (dle (.var 1) (.var 0)) (dlt (.var 0) (.var 2)))
      (.neg (bitD (.var 8) (cellT3346 (.var 3) (.var 4) (.var 5) (.var 6)
        (.add (.var 7) (.var 1)) (.succ (.var 0))))))
def restoreCoreD3346:DFormula:=dand
  (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5)
    (.add (.var 6) (.var 0)) (nTerm3101 15)))
  (dand (bitD (.var 7) (headT3346 (.var 2) (.var 3) (.var 4) (.var 5)
    (.add (.var 6) (.var 0)) (.succ (.var 0))))
   (dand visitedD3346
    (dand unvisitedD3346
      (dand (twoBitsD3346 (.var 7) (cellT3346 (.var 2) (.var 3) (.var 4) (.var 5)
        (.add (.var 6) (.var 0)) .zero))
      (twoBitsD3346 (.var 7) (cellT3346 (.var 2) (.var 3) (.var 4) (.var 5)
        (.add (.var 6) (.var 0)) (.succ (.var 1))))))))
def restoreD3346:DFormula:=.imp (dle (.var 0) (.var 1)) restoreCoreD3346
def restoreBaseEnv3346(A:Arithmetic.{0})(s q b n T start W:A.α):A.Env:=
  fun i=>if i=0 then s else if i=1 then q else if i=2 then b else if i=3 then n else
    if i=4 then T else if i=5 then start else W
def oneBits3346(W pos:A.α):Prop:=¬(M).bit pos W∧(M).bit (sc M pos) W
def twoBits3346(W pos:A.α):Prop:=(M).bit pos W∧¬(M).bit (sc M pos) W
def RestoreCore3346(k s q b n T start W:A.α):Prop:=
  (M).bit (stateAtI M q b n T (A.add start k) (num M 15)) W∧
  (M).bit (headAtI M q b n T (A.add start k) (num M 4) (A.succ k)) W ∧
    (∀p,ltP A p k→ oneBits3346 A P W (cellAtI M q b n T (A.add start k) (num M 4) (A.succ p)))∧
    (∀p,leP A k p→ltP A p s→¬(M).bit (cellAtI M q b n T (A.add start k) (num M 4) (A.succ p)) W)∧
    twoBits3346 A P W (cellAtI M q b n T (A.add start k) (num M 4) A.zero)∧
    twoBits3346 A P W (cellAtI M q b n T (A.add start k) (num M 4) (A.succ s))

theorem restoreExact3346(k s q b n T start W:A.α):
    feval E (Arithmetic.push k (restoreBaseEnv3346 A s q b n T start W)) restoreD3346↔
    (leP A k s→RestoreCore3346 A P k s q b n T start W):=by
  unfold restoreD3346
  change (feval E _ (dle _ _)→feval E _ restoreCoreD3346)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold restoreCoreD3346 RestoreCore3346
  simp only [Arithmetic.dand_eval]
  rw [bitD_internal E H Q,stateTExact3346 A P,
      bitD_internal E H Q,headTExact3346 A P,
      twoBitsExact3346 A P,twoBitsExact3346 A P,cellTExact3346 A P,cellTExact3346 A P,nTermEval3101 A P]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr
  · unfold visitedD3346
    change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (restoreBaseEnv3346 A s q b n T start W)))
      (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
    apply forall_congr';intro p
    rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,cellTExact3346 A P]
    rfl
  · apply and_congr _ Iff.rfl
    unfold unvisitedD3346
    change (∀p,feval E (Arithmetic.push p (Arithmetic.push k (restoreBaseEnv3346 A s q b n T start W)))
      (dand _ _)→¬feval E _ (bitD _ _))↔_
    apply forall_congr';intro p
    rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,bitD_internal E H Q,cellTExact3346 A P]
    exact ⟨fun h hk hs=>h ⟨hk,hs⟩,fun h hh=>h hh.1 hh.2⟩
#print axioms headTExact3346
#print axioms cellTExact3346
#print axioms oneBitsExact3346
#print axioms twoBitsExact3346
#print axioms restoreExact3346
end ATG.PAResearch.L3346
