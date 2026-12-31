import FrameSyntax3409
import OutputStep3463
namespace ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356
open Arithmetic (feval teval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

def outBitT3463(q b n T row j:PATerm):PATerm:=
 .add (rowBaseT q b n T row) (.add (outBaseT q n T) (.add (.succ T) j))
include P in
theorem outBitTExact3463(ρ:A.Env)(q b n T row j:PATerm):
 teval E ρ (outBitT3463 q b n T row j)=
 sOutBit M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ j):=by
 simp only [outBitT3463,rowBaseT,outBaseT,cellBaseT,headBaseT,Arithmetic.teval,coeffTExact3356 A P,sOutBit,sRowBase,sRowSize,sOutBase,sCellBase,sHeadBase,scEq3005 A P]
 rfl

def bothImp3463(a b:DFormula):DFormula:=dand (.imp a b) (.imp b a)
include P in
theorem bothImpExact3463(ρ:A.Env)(a b:DFormula):
 feval E ρ (bothImp3463 a b)↔(feval E ρ a↔feval E ρ b):=by
 rw [bothImp3463,Arithmetic.dand_eval]
 change ((feval E ρ a→feval E ρ b)∧(feval E ρ b→feval E ρ a))↔_
 exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

-- The actual old output prefix persists in row, whose one-hot length is
-- at least out. Both row indices and every represented bit are literal.
def prefixD3463(q b n T row start out W:PATerm):DFormula:=
 let q2:=liftT (liftT q);let b2:=liftT (liftT b)
 let n2:=liftT (liftT n);let T2:=liftT (liftT T)
 let row2:=liftT (liftT row);let start2:=liftT (liftT start);let W2:=liftT (liftT W)
 .ex (dand (dle (liftT out) (.var 0))
   (dand (dle (.var 0) (liftT T))
    (dand (bitD (liftT W) (outLenT (liftT q) (liftT b) (liftT n) (liftT T) (liftT row) (.var 0)))
      (.all (.imp (dlt (.var 0) (liftT (liftT out)))
       (bothImp3463 (bitD W2 (outBitT3463 q2 b2 n2 T2 start2 (.var 0)))
         (bitD W2 (outBitT3463 q2 b2 n2 T2 row2 (.var 0)))))))))
def OutputPrefix3463(q b n T row start out W:A.α):Prop:=
 ∃l,leP A out l∧leP A l T∧(M).bit (sOutLen M q b n T row l) W∧
 ∀j,ltP A j out→((M).bit (sOutBit M q b n T start j) W↔(M).bit (sOutBit M q b n T row j) W)
include P in
theorem prefixDExact3463(ρ:A.Env)(q b n T row start out W:PATerm):
 feval E ρ (prefixD3463 q b n T row start out W)↔
 OutputPrefix3463 A P (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ start) (teval E ρ out) (teval E ρ W):=by
 unfold prefixD3463 OutputPrefix3463
 change (∃l,feval E (Arithmetic.push l ρ) (dand _ _))↔_
 apply exists_congr;intro l
 rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,
   bitD_internal E H Q,outLenTExact A P]
 simp only [Arithmetic.teval,Arithmetic.liftT_eval]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 change (∀j,feval E (Arithmetic.push j (Arithmetic.push l ρ)) (dlt _ _)→feval E _ (bothImp3463 _ _))↔_
 apply forall_congr';intro j
 rw [Arithmetic.dlt_eval E H,bothImpExact3463 A P,bitD_internal E H Q,bitD_internal E H Q,outBitTExact3463 A P,outBitTExact3463 A P]
 simp only [Arithmetic.teval,Arithmetic.liftT_eval]
 rfl
#print axioms outBitTExact3463
#print axioms bothImpExact3463
#print axioms prefixDExact3463
end ATG.PAResearch.ROOT3463
