import TerminalRoute3499
namespace ATG.PAResearch.A3505
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3388 ATG.PAResearch.D3444
open ATG.PAResearch.D3436 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.Z3499
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic(feval teval)
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
noncomputable def liveBoundaryOrd3505(q z:A.α)(side:Nat):A.α:=
 A.add (affineI3356 A P (addAff3356 (339477*side,18*side) (oldOff3364 1)) q) z
include P in
theorem liveBoundaryEq3505(q z:A.α)(side:Nat):
 liveBoundaryOrd3505 A P q z side=phaseOrdinal3444 A P q z side 1 0:=by
 unfold liveBoundaryOrd3505 phaseOrdinal3444
 change _=A.add _ (A.add (A.mul (num M 1) z) A.zero)
 rw [(C).add0,show num M 1=oneA A from zero_add A C _,one_mul A C]

include P in
theorem liveArriveShape3505(q z:A.α)(m:Fin 2)(hz:ltP A z q):
 shapeAt3380 A P q (arriveOrd3499 A P q z (2*m.val)) (.arrive m z):=by
 refine ⟨?_,?_⟩
 · change ltP A z (affineI3356 A P (1,2) q)
   rw [arrivalSizeExact3380 A P]
   exact lt_trans A C _ _ _ hz (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))
 · rcases (show m.val=0∨m.val=1 by have :=m.isLt;omega) with hm|hm
   · have he:m=0:=Fin.ext hm;subst m;rfl
   · have he:m=1:=Fin.ext hm;subst m;rfl

noncomputable def liveFinishRow3505(q z:A.α)(side mv v:Nat):RowVals A:=
 if moving3499 side mv then ⟨arriveOrd3499 A P q z mv,num M 2,num M v,num M 1,num M 1,num M mv,A.zero⟩
 else ⟨liveBoundaryOrd3505 A P q z side,num M 2,num M v,num M 1,num M 1,num M 1,A.zero⟩

include P in
theorem liveFinishCore3505(ρ:A.Env)(r z:A.α)(side:Fin 3)(mv v:Nat)
 (hr:ltP A r (A.mul (num M 972) (ρ 2)))(hz:ltP A z (ρ 2))(hv:v<3)(hm:mv<3)(hg:goodSide side.val v=true)
 (hd:destRel3229 A P (ρ 2) (ρ 3) (ρ 4) (ρ 5) r z)
 (ha:pairAtI M (ρ 4) (actionAtI M (ρ 2) (ρ 3) r (num M 5)) (num M mv)):
 CoreRel A P ρ (phaseOrdinal3444 A P (ρ 2) r side.val 26 0) (num M 2) (num M v)
   (liveFinishRow3505 A P (ρ 2) z side.val mv v):=by
 let q:=ρ 2
 let x:=phaseOrdinal3444 A P q r side.val 26 0
 let c:=liveFinishRow3505 A P q z side.val mv v
 let η:=openEnv3380 A (coreEnv3444 A P ρ x 2 v c) r z
 apply coreCase3444 A P ρ x 2 v c (.old side 26 0 r) z (by decide) hv
 · exact oldOrdinalExact3444 A P q r side 26 0 ⟨by decide,hr⟩
 · change destNeeded3380 A P (coreEnv3444 A P ρ x 2 v c) (.old side 26 0 r) v z
   simpa [destNeeded3380,needsDest3380,hg,paramOf3380,coreEnv3444,valsEnv,coreTail,Arithmetic.push,q] using hd
 · change feval E η (oldDispatch3364 side.val 26 0 2 v)
   have he:oldDispatch3364 side.val 26 0 2 v=branchAction 5 (finishCase side.val 2 v):=by
     unfold oldDispatch3364;simp [hg,Id.run,pure,Bind.bind]
   rw [he,branchActionExact3364 A P]
   refine ⟨mv,hm,ha,?_⟩
   unfold finishCase
   rw [Arithmetic.dor_eval]
   left
   rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
   refine ⟨hz,?_⟩
   change feval E η (if moving3499 side.val mv then outD3364 (arrT mv zT) 2 v 1 mv
     else outD3364 (indexT3364 side.val 1 qT zT) 2 v 1 1)
   split <;> rename_i hh
   · rw [outExact3364 A P]
     change c.d=teval E η (arrT mv zT) ∧ c.w0=num M 2∧c.w1=num M v∧c.im=num M 1∧c.m0=num M 1∧c.m1=num M mv∧c.out=num M 0
     refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [c,liveFinishRow3505,hh,show num M 0=A.zero from rfl]
     unfold arrT arriveOrd3499
     simp only [Arithmetic.teval,affineTExact3356 A P]
     rfl
   · rw [outExact3364 A P]
     change c.d=teval E η (indexT3364 side.val 1 qT zT) ∧ c.w0=num M 2∧c.w1=num M v∧c.im=num M 1∧c.m0=num M 1∧c.m1=num M 1∧c.out=num M 0
     refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> try simp [c,liveFinishRow3505,hh,show num M 0=A.zero from rfl]
     unfold indexT3364 liveBoundaryOrd3505
     simp only [Arithmetic.teval,affineTExact3356 A P]
     rfl

noncomputable def liveArrivalRow3505(q z:A.α)(m v:Nat):RowVals A:=
 ⟨liveBoundaryOrd3505 A P q z (arrivalSide3499 (2*m) v),num M 2,num M v,num M 1,num M 1,num M 1,A.zero⟩
include P in
theorem liveArrivalCore3505(ρ:A.Env)(z:A.α)(m:Fin 2)(v:Nat)(hz:ltP A z (ρ 2))(hv:v<3):
 CoreRel A P ρ (arriveOrd3499 A P (ρ 2) z (2*m.val)) (num M 2) (num M v)
   (liveArrivalRow3505 A P (ρ 2) z m.val v):=by
 let q:=ρ 2
 let x:=arriveOrd3499 A P q z (2*m.val)
 let c:=liveArrivalRow3505 A P q z m.val v
 let η:=openEnv3380 A (coreEnv3444 A P ρ x 2 v c) z A.zero
 apply coreCase3444 A P ρ x 2 v c (.arrive m z) A.zero (by decide) hv
 · exact liveArriveShape3505 A P q z m hz
 · trivial
 · change feval E η (arrivalD3364 (2*m.val) 2 v)
   unfold arrivalD3364
   rw [Arithmetic.dor_eval]
   left
   rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,outExact3364 A P]
   refine ⟨hz,?_⟩
   refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
   change liveBoundaryOrd3505 A P q z (arrivalSide3499 (2*m.val) v)=
     teval E η (indexT3364 (arrivalSide3499 (2*m.val) v) 1 qT pT)
   unfold indexT3364 liveBoundaryOrd3505
   simp only [Arithmetic.teval,affineTExact3356 A P]
   rfl
#print axioms liveBoundaryEq3505
#print axioms liveArriveShape3505
#print axioms liveFinishCore3505
#print axioms liveArrivalCore3505
end ATG.PAResearch.A3505
