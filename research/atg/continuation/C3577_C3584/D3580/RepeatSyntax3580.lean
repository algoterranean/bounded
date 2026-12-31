import OtherBlock3572
namespace ATG.PAResearch.D3580
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

noncomputable def blockStride3580(m:A.α):A.α:=A.add (A.succ m) (A.succ m)
noncomputable def blockRow3580(start m k:A.α):A.α:=A.add start (A.mul (blockStride3580 A m) k)
include P in
theorem blockRowSucc3580(start m k:A.α):
 blockRow3580 A start m (A.succ k)=A.add (sc M (A.add (blockRow3580 A start m k) m)) (A.succ m):=by
 unfold blockRow3580
 rw [(C).mulS,←add_assoc A C]
 let z:=A.add start (A.mul (blockStride3580 A m) k)
 change A.add z (blockStride3580 A m)=A.add (sc M (A.add z m)) (A.succ m)
 unfold blockStride3580
 rw [←add_assoc A C,scEq3005 A P,(C).addS z m]
include P in
theorem blockSrcSucc3580(m k:A.α):
 A.add (A.succ (A.mul m k)) m=A.succ (A.mul m (A.succ k)):=by rw [succ_add A C,(C).mulS]
include P in
theorem blockDataIndex3580(m k K x p:A.α)
 (hk:ltP A k K)(hm:ltP A p m)(hx:leP A (A.mul m K) x):
 ltP A (A.add (A.mul m k) p) x:=by
 apply lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ (A.mul m k) hm)
 rw [←(C).mulS]
 exact le_trans A C _ _ _ (mul_mono_left A C _ _ m ((succ_le_lt A C _ _).mpr hk)) hx

-- The environment is k,K,q,b,n,T,start,W,S,m,ip,head3,head4.
def blockRowT3580(o:Nat):PATerm:=
 .add (.var (o+6)) (.mul (.add (.succ (.var (o+9))) (.succ (.var (o+9)))) (.var o))
def blockCellT3580(o u:Nat)(p:PATerm):PATerm:=
 anyCellT3540 (.var (o+2)) (.var (o+3)) (.var (o+4)) (.var (o+5)) (blockRowT3580 o) (nTerm3101 u) p
def blockOldT3580(u:Nat):PATerm:=anyCellT3540 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (nTerm3101 u) (.var 0)
def blockCellsD3580(u:Nat):DFormula:=.all (.imp (dle (.var 0) (.var 6))
 (dand (bitIffD3564 (.var 8) (blockOldT3580 u) (blockCellT3580 1 u (.var 0)))
  (bitIffD3564 (.var 8) (.add (blockOldT3580 u) (nTerm3101 1)) (.add (blockCellT3580 1 u (.var 0)) (nTerm3101 1)))))
def blockHeadD3580(u:Nat)(p:PATerm):DFormula:=
 bitD (.var 7) (anyHeadT3540 (.var 2) (.var 3) (.var 4) (.var 5) (blockRowT3580 0) (nTerm3101 u) p)
def blockDstOneD3580(u:Nat):DFormula:=.all (.imp (dlt (.var 0) (.var 1))
 (oneBitsD3346 (.var 8) (blockCellT3580 1 u (.succ (.var 0)))))
def blockDstZeroD3580(u:Nat):DFormula:=.all (.imp (dle (.var 0) (.var 6))
 (.imp (dlt (.var 1) (.var 0)) (zeroBitsD3548 (.var 8) (blockCellT3580 1 u (.var 0)))))
def blockCoreD3580(parity:Bool):DFormula:=
 let u:=if parity then 2 else 0
 let v:=if parity then 0 else 2
 dand (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (blockRowT3580 0) (.var 8)))
 (dand (bitD (.var 7) (inputT3386 (.var 2) (.var 3) (.var 4) (.var 5) (blockRowT3580 0) (.var 10)))
 (dand (blockHeadD3580 u (.succ (.mul (.var 9) (.var 0))))
 (dand (blockHeadD3580 1 (.succ .zero))
 (dand (blockHeadD3580 v (.succ (.var 0)))
 (dand (blockHeadD3580 3 (.var 11))
 (dand (blockHeadD3580 4 (.var 12))
 (dand (blockCellsD3580 u)
 (dand (blockCellsD3580 1)
 (dand (blockCellsD3580 3)
 (dand (blockCellsD3580 4)
 (dand (twoBitsD3346 (.var 7) (blockCellT3580 0 v .zero))
 (dand (blockDstOneD3580 v) (blockDstZeroD3580 v)))))))))))))
def blockD3580(parity:Bool):DFormula:=.imp (dle (.var 0) (.var 1)) (blockCoreD3580 parity)
def blockEnv3580(K q b n T start W S m ip h3 h4:A.α):A.Env:=
 fun i=>if i=0 then K else if i=1 then q else if i=2 then b else if i=3 then n else if i=4 then T
 else if i=5 then start else if i=6 then W else if i=7 then S else if i=8 then m else if i=9 then ip else if i=10 then h3 else h4
def BlockCore3580(k q b n T start W S m ip h3 h4:A.α)(parity:Bool):Prop:=
 let row:=blockRow3580 A start m k
 let u:=srcLane3540 A P parity
 let v:=dstLane3556 A P parity
 (M).bit (stateAtI M q b n T row S) W∧
 (M).bit (inputAtI M q b n T row ip) W∧
 (M).bit (headAtI M q b n T row u (A.succ (A.mul m k))) W∧
 (M).bit (headAtI M q b n T row (num M 1) (A.succ A.zero)) W∧
 (M).bit (headAtI M q b n T row v (A.succ k)) W∧
 (M).bit (headAtI M q b n T row (num M 3) h3) W∧
 (M).bit (headAtI M q b n T row (num M 4) h4) W∧
 RowCells3572 A P q b n T start row W u∧
 RowCells3572 A P q b n T start row W (num M 1)∧
 RowCells3572 A P q b n T start row W (num M 3)∧
 RowCells3572 A P q b n T start row W (num M 4)∧
 twoBits3346 A P W (cellAtI M q b n T row v A.zero)∧
 (∀p,ltP A p k→ oneBits3346 A P W (cellAtI M q b n T row v (A.succ p)))∧
 (∀p,leP A p T→ltP A k p→zeroBits3548 A P W (cellAtI M q b n T row v p))
include P in
theorem blockCellsExact3580(k K q b n T start W S m ip h3 h4:A.α)(u:Nat):
 feval E (Arithmetic.push k (blockEnv3580 A K q b n T start W S m ip h3 h4)) (blockCellsD3580 u)↔
 RowCells3572 A P q b n T start (blockRow3580 A start m k) W (num M u):=by
 unfold blockCellsD3580 RowCells3572
 change (∀p,feval E _ (dle _ _)→feval E _ (dand _ _))↔_
 apply forall_congr'
 intro p
 rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,bitIffExact3564 A P,bitIffExact3564 A P]
 unfold blockOldT3580 blockCellT3580
 rw [echoCellSuccExact3564 A P,echoCellSuccExact3564 A P,anyCellExact3540 A P,anyCellExact3540 A P,nTermEval3101 A P]
 rfl
include P in
theorem blockCoreExact3580(k K q b n T start W S m ip h3 h4:A.α)(parity:Bool):
 feval E (Arithmetic.push k (blockEnv3580 A K q b n T start W S m ip h3 h4)) (blockD3580 parity)↔
 (leP A k K→BlockCore3580 A P k q b n T start W S m ip h3 h4 parity):=by
 unfold blockD3580
 change (feval E _ (dle _ _)→feval E _ (blockCoreD3580 parity))↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold blockCoreD3580 BlockCore3580
 simp only [Arithmetic.dand_eval,blockHeadD3580,bitD_internal E H Q,stateTExact3346 A P,inputTExact3386 A P,anyHeadExact3540 A P,nTermEval3101 A P]
 rw [blockCellsExact3580 A P,blockCellsExact3580 A P,blockCellsExact3580 A P,blockCellsExact3580 A P,
   twoBitsExact3346 A P,blockCellT3580,anyCellExact3540 A P,nTermEval3101 A P]
 have hv:num M (if parity then 0 else 2)=dstLane3556 A P parity:=by cases parity <;> rfl
 rw [hv]
 -- Head and preserved-cell fields are definitionally identical.
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · unfold blockDstOneD3580
   change (∀p,feval E _ (dlt _ _)→feval E _ (oneBitsD3346 _ _))↔_
   apply forall_congr'
   intro p
   rw [Arithmetic.dlt_eval E H,oneBitsExact3346 A P,blockCellT3580,anyCellExact3540 A P,nTermEval3101 A P,hv]
   rfl
 · unfold blockDstZeroD3580
   change (∀p,feval E _ (dle _ _)→feval E _ (dlt _ _)→feval E _ (zeroBitsD3548 _ _))↔_
   apply forall_congr'
   intro p
   rw [Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,zeroBitsExact3548 A P,blockCellT3580,anyCellExact3540 A P,nTermEval3101 A P,hv]
   rfl
#print axioms blockRowSucc3580
#print axioms blockSrcSucc3580
#print axioms blockDataIndex3580
#print axioms blockCellsExact3580
#print axioms blockCoreExact3580
end ATG.PAResearch.D3580
