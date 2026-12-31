import CoreSelect3444
import RightMicro3468
import OriginClear3481
namespace ATG.PAResearch.Z3499
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3388 ATG.PAResearch.D3444
open ATG.PAResearch.D3436 ATG.PAResearch.D3452 ATG.PAResearch.D3468
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic(feval teval)
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def termDest3499(q:A.α)(sg:Nat):A.α:=if sg=0 then q else A.succ q
noncomputable def clearFindOrd3499(q:A.α)(side sg:Nat):A.α:=
 affineI3356 A P (1018433,58+2*side+sg) q
noncomputable def arriveOrd3499(q z:A.α)(mv:Nat):A.α:=
 A.add (affineI3356 A P (1018431+mv/2,54+2*(mv/2)) q) z
def moving3499(side mv:Nat):Bool:= !(mv==1 || (mv==0 && side==0) || (mv==2 && side==2))
def arrivalSide3499(mv v:Nat):Nat:=if v==2 then (if mv==0 then 0 else 2) else 1

include P in
theorem clearFindBound3499(q:A.α)(side:Fin 3)(sg:Fin 2):
 ltP A (clearFindOrd3499 A P q side.val sg.val) (coreCnt A P q):=by
 apply shapeAddressBound A P q _ (.clean 0 side sg)
 refine ⟨trivial,?_⟩
 change affineI3356 A P (1018433,58+2*side.val+sg.val) q=
   A.add (affineI3356 A P (predictedOff3372 83) q) (num M (2*side.val+sg.val))
 rw [show predictedOff3372 83=(1018433,58) by decide]
 rw [Nat.add_assoc]
 exact affineConst3380 A P q (1018433,58) (2*side.val+sg.val)

include P in
theorem arriveShape3499(q:A.α)(m sg:Fin 2):
 shapeAt3380 A P q (arriveOrd3499 A P q (termDest3499 A q sg.val) (2*m.val))
   (.arrive m (termDest3499 A q sg.val)):=by
 refine ⟨?_,?_⟩
 · change ltP A (termDest3499 A q sg.val) (affineI3356 A P (1,2) q)
   rw [arrivalSizeExact3380 A P]
   unfold termDest3499
   split
   · exact lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _)
   · exact lt_self_succ A C _
 · have hm:=m.isLt
   have he:m.val=0∨m.val=1:=by omega
   rcases he with hm|hm
   · have he:m=0:=Fin.ext hm
     subst m;rfl
   · have he:m=1:=Fin.ext hm
     subst m;rfl

noncomputable def finishRow3499(q:A.α)(side sg mv v:Nat):RowVals A:=
 if moving3499 side mv then
   ⟨arriveOrd3499 A P q (termDest3499 A q sg) mv,num M 2,num M v,num M 1,num M 1,num M mv,A.zero⟩
 else
   ⟨clearFindOrd3499 A P q side sg,num M 2,num M v,num M 1,num M 2,num M 1,A.zero⟩

-- Exact literal source finish dispatcher. The decoded source row is
-- physically paid and the destination comes from its rank bits.
-- No terminal sign asserted merely by the wrapper branch ordinal.
include P in
theorem terminalFinishCore3499(ρ:A.Env)(r:A.α)(side:Fin 3)(sg:Fin 2)(mv v:Nat)
 (hr:ltP A r (A.mul (num M 972) (ρ 2)))(hv:v<3)(hm:mv<3)(hg:goodSide side.val v=true)
 (hd:destRel3229 A P (ρ 2) (ρ 3) (ρ 4) (ρ 5) r (termDest3499 A (ρ 2) sg.val))
 (ha:pairAtI M (ρ 4) (actionAtI M (ρ 2) (ρ 3) r (num M 5)) (num M mv)):
 CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) r side.val 26 0) (num M 2) (num M v)
   (finishRow3499 A P (ρ 2) side.val sg.val mv v):=by
 let q:=ρ 2
 let z:=termDest3499 A q sg.val
 let x:=phaseOrdinal3444 A P q r side.val 26 0
 let c:=finishRow3499 A P q side.val sg.val mv v
 let η:=openEnv3380 A (coreEnv3444 A P ρ x 2 v c) r z
 apply coreCase3444 A P ρ x 2 v c (.old side 26 0 r) z (by decide) hv
 · exact oldOrdinalExact3444 A P q r side 26 0 ⟨by decide,hr⟩
 · change destNeeded3380 A P (coreEnv3444 A P ρ x 2 v c) (.old side 26 0 r) v z
   simpa [destNeeded3380,needsDest3380,hg,paramOf3380,coreEnv3444,valsEnv,coreTail,Arithmetic.push,q,z] using hd
 · change feval E η (oldDispatch3364 side.val 26 0 2 v)
   have he:oldDispatch3364 side.val 26 0 2 v=branchAction 5 (finishCase side.val 2 v):=by
     unfold oldDispatch3364; simp [hg,Id.run,pure,Bind.bind]
   rw [he,branchActionExact3364 A P]
   refine ⟨mv,hm,ha,?_⟩
   unfold finishCase
   rw [Arithmetic.dor_eval,Arithmetic.dand_eval]
   right
   rw [Arithmetic.dor_eval]
   have hsg:sg.val=0∨sg.val=1:=by have h:=sg.isLt;omega
   rcases hsg with hs|hs
   · left
     rw [Arithmetic.dand_eval]
     constructor
     · change z=q; simp [z,termDest3499,hs]
     · change feval E η (if moving3499 side.val mv then outD3364 (arrT mv (.add qT (coeffT3356 0))) 2 v 1 mv
         else outD3364 (clearT 0 side.val 0) 2 v 2 1)
       split <;> rename_i hh
       · rw [outExact3364 A P]
         change c.d=teval E η (arrT mv (.add qT (coeffT3356 0))) ∧
           c.w0=num M 2∧c.w1=num M v∧c.im=num M 1∧c.m0=num M 1∧c.m1=num M mv∧c.out=num M 0
         have hd0:c.d=arriveOrd3499 A P q q mv:=by simp [c,finishRow3499,hh,hs,termDest3499]
         refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [c,finishRow3499,hh,show num M 0=A.zero from rfl]
         rw [hs]
         unfold arrT qT arriveOrd3499
         simp only [Arithmetic.teval,affineTExact3356 A P,coeffTExact3356 A P]
         change A.add (affineI3356 A P (1018431+mv/2,54+2*(mv/2)) q) q =
           A.add (affineI3356 A P (1018431+mv/2,54+2*(mv/2)) q) (A.add q (num M 0))
         change _ = A.add _ (A.add q A.zero)
         rw [(C).add0]
       · rw [outExact3364 A P]
         change c.d=teval E η (clearT 0 side.val 0) ∧
           c.w0=num M 2∧c.w1=num M v∧c.im=num M 1∧c.m0=num M 2∧c.m1=num M 1∧c.out=num M 0
         have hd0:c.d=clearFindOrd3499 A P q side.val 0:=by simp [c,finishRow3499,hh,hs]
         refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [c,finishRow3499,hh,show num M 0=A.zero from rfl]
         rw [hs]
         unfold clearT qT
         rw [affineTExact3356 A P]; rfl
   · right
     rw [Arithmetic.dand_eval]
     constructor
     · change z=A.succ q; simp [z,termDest3499,hs]
     · change feval E η (if moving3499 side.val mv then outD3364 (arrT mv (.add qT (coeffT3356 1))) 2 v 1 mv
         else outD3364 (clearT 0 side.val 1) 2 v 2 1)
       split <;> rename_i hh
       · rw [outExact3364 A P]
         change c.d=teval E η (arrT mv (.add qT (coeffT3356 1))) ∧
           c.w0=num M 2∧c.w1=num M v∧c.im=num M 1∧c.m0=num M 1∧c.m1=num M mv∧c.out=num M 0
         have hd1:c.d=arriveOrd3499 A P q (A.succ q) mv:=by simp [c,finishRow3499,hh,hs,termDest3499]
         refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [c,finishRow3499,hh,show num M 0=A.zero from rfl]
         rw [hs]
         unfold arrT qT arriveOrd3499
         simp only [Arithmetic.teval,affineTExact3356 A P,coeffTExact3356 A P]
         change A.add (affineI3356 A P (1018431+mv/2,54+2*(mv/2)) q) (A.succ q)=
           A.add (affineI3356 A P (1018431+mv/2,54+2*(mv/2)) q) (A.add q (num M 1))
         rw [numSucc2973 A P 0]
         simp only [show num M 0=A.zero from rfl,(C).addS,(C).add0]
       · rw [outExact3364 A P]
         change c.d=teval E η (clearT 0 side.val 1) ∧
           c.w0=num M 2∧c.w1=num M v∧c.im=num M 1∧c.m0=num M 2∧c.m1=num M 1∧c.out=num M 0
         have hd1:c.d=clearFindOrd3499 A P q side.val 1:=by simp [c,finishRow3499,hh,hs]
         refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [c,finishRow3499,hh,show num M 0=A.zero from rfl]
         rw [hs]
         unfold clearT qT
         rw [affineTExact3356 A P]; rfl

noncomputable def arrivalRow3499(q:A.α)(m sg v:Nat):RowVals A:=
 ⟨clearFindOrd3499 A P q (arrivalSide3499 (2*m) v) sg,num M 2,num M v,num M 1,num M 2,num M 1,A.zero⟩

include P in
theorem terminalArrivalCore3499(ρ:A.Env)(m sg:Fin 2)(v:Nat)(hv:v<3):
 CoreRel A P ρ (arriveOrd3499 A P (ρ 2) (termDest3499 A (ρ 2) sg.val) (2*m.val))
   (num M 2) (num M v) (arrivalRow3499 A P (ρ 2) m.val sg.val v):=by
 let q:=ρ 2
 let z:=termDest3499 A q sg.val
 let x:=arriveOrd3499 A P q z (2*m.val)
 let c:=arrivalRow3499 A P q m.val sg.val v
 let η:=openEnv3380 A (coreEnv3444 A P ρ x 2 v c) z A.zero
 apply coreCase3444 A P ρ x 2 v c (.arrive m z) A.zero (by decide) hv
 · exact arriveShape3499 A P q m sg
 · trivial
 · change feval E η (arrivalD3364 (2*m.val) 2 v)
   unfold arrivalD3364
   rw [Arithmetic.dor_eval]
   right
   rw [Arithmetic.dor_eval]
   have hsg:sg.val=0∨sg.val=1:=by have h:=sg.isLt;omega
   rcases hsg with hs|hs
   · left
     rw [Arithmetic.dand_eval]
     simp only [BEq.rfl,if_true]
     rw [outExact3364 A P]
     refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
     · change z=q;simp [z,termDest3499,hs]
     · change clearFindOrd3499 A P q (arrivalSide3499 (2*m.val) v) sg.val=teval E η (clearT 0 (arrivalSide3499 (2*m.val) v) 0)
       rw [hs];unfold clearFindOrd3499 clearT qT
       rw [affineTExact3356 A P];rfl
   · right
     rw [Arithmetic.dand_eval]
     simp only [BEq.rfl,if_true]
     rw [outExact3364 A P]
     refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
     · change z=A.succ q;simp [z,termDest3499,hs]
     · change clearFindOrd3499 A P q (arrivalSide3499 (2*m.val) v) sg.val=teval E η (clearT 0 (arrivalSide3499 (2*m.val) v) 1)
       rw [hs];unfold clearFindOrd3499 clearT qT
       rw [affineTExact3356 A P];rfl

#print axioms clearFindBound3499
#print axioms arriveShape3499
#print axioms terminalFinishCore3499
#print axioms terminalArrivalCore3499
end ATG.PAResearch.Z3499
