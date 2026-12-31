import RowLiteral3356
import CoreBlocks3356
import ChooseRow3356
namespace ATG.PAResearch.D3364
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.L3229
open Arithmetic (teval feval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P

-- Fixed external tag positions are exactly D3348 oldBlocks3356 order.
-- Literal state term for side 0=L,1=D,2=R, block and local offset.
def oldOff3364(block:Nat):Aff3356:=sumAff3356 (oldBlocks3356.take block)
def indexT3364(side block:Nat)(q loc:PATerm):PATerm:=
  .add (affineT3356 (addAff3356 (339477*side,18*side) (oldOff3364 block)) q) loc

def scale3364(k c:Nat)(p:PATerm):PATerm:=
  .add (.mul (coeffT3356 k) p) (coeffT3356 c)

-- Output relation free [d,write0,write1,inputMove,move0,move1,out,...].
-- The original read-only head is never moved by the query kernel; the
-- source virtual input move is paid on tape1 instead.
def outD3364(d:PATerm)(w v m0 m1:Nat):DFormula:=
  dand (.eq (.var 0) d)
    (dand (eqNum3101 (.var 1) w)
      (dand (eqNum3101 (.var 2) v)
        (dand (eqNum3101 (.var 3) 1)
          (dand (eqNum3101 (.var 4) m0)
            (dand (eqNum3101 (.var 5) m1) (eqNum3101 (.var 6) 0))))))

include P in
theorem outExact3364(ρ:A.Env)(d:PATerm)(w v m0 m1:Nat):
    feval E ρ (outD3364 d w v m0 m1)↔
    ρ 0=teval E ρ d∧ρ 1=num M w∧ρ 2=num M v∧ρ 3=num M 1∧
      ρ 4=num M m0∧ρ 5=num M m1∧ρ 6=num M 0 :=by
  unfold outD3364
  simp only [Arithmetic.dand_eval,eqNumEval3101 A P]
  rfl

-- Extra literal source parameters after seven output fields:
-- [param,q,b,E,R,z] = vars 7..12; z is decoded destination when finish.
def pT : PATerm:=.var 7
def qT : PATerm:=.var 8
def bT : PATerm:=.var 9
def eT : PATerm:=.var 10
def zT : PATerm:=.var 12

def st(side block rad slot:Nat):PATerm:=
  indexT3364 side block qT (scale3364 rad slot pT)
def termSign(sign:Nat):PATerm:=affineT3356 (1018433,72+sign) qT
def arrT(mv:Nat)(d:PATerm):PATerm:=
  .add (affineT3356 (1018431+mv/2,54+2*(mv/2)) qT) d
def clearT(phase side sign:Nat):PATerm:=
  affineT3356 (1018433,58+6*phase+2*side+sign) qT
def qrewT(sign:Nat):PATerm:=affineT3356 (1018433,70+sign) qT

def goodSide(side v:Nat):Bool:=if side=1 then v<2 else v=2
def virtual(side v:Nat):Nat:=if side=0 then 0 else if side=2 then 3 else v+1

def sourceGuard(j value:Nat):DFormula:=
  pairD3356 eT (actionT3356 qT bT pT (coeffT3356 j)) (coeffT3356 value)
def branchAction(j:Nat)(f:Nat→DFormula):DFormula:=
  dor (dand (sourceGuard j 0) (f 0))
    (dor (dand (sourceGuard j 1) (f 1)) (dand (sourceGuard j 2) (f 2)))

include P in
theorem sourceGuardExact3364(ρ:A.Env)(j value:Nat):
    feval E ρ (sourceGuard j value)↔
      pairAtI M (ρ 10) (actionAtI M (ρ 8) (ρ 9) (ρ 7) (num M j)) (num M value):=by
  unfold sourceGuard
  rw [pairDExact3356 A P,actionTExact3356 A P,coeffTExact3356 A P,coeffTExact3356 A P]
  rfl

include P in
theorem branchActionExact3364(ρ:A.Env)(j:Nat)(f:Nat→DFormula):
    feval E ρ (branchAction j f)↔
      ∃x:Nat,x<3∧pairAtI M (ρ 10) (actionAtI M (ρ 8) (ρ 9) (ρ 7) (num M j)) (num M x)∧feval E ρ (f x):=by
  unfold branchAction
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,sourceGuardExact3364 A P]
  constructor
  · rintro (h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  · rintro ⟨x,hx,h⟩
    have h0:x=0∨x=1∨x=2:=by omega
    rcases h0 with rfl|rfl|rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

-- Decode externally finite partial-read slot into track and ternary
-- accumulator; unlike q and p no internal unbounded enumeration.
def readSlot3364(slot:Nat):Nat×Nat :=
  if slot<1 then (0,slot) else if slot<4 then (1,slot-1)
  else if slot<13 then (2,slot-4) else if slot<40 then (3,slot-13)
  else (4,slot-40)

-- Exact finish output for a decoded genuine source destination z and
-- an input move. Source destination guard is supplied by RowLiteral3356.
def finishCase(side w v mv:Nat):DFormula:=
  let moving:= !(mv==1 || (mv==0 && side==0) || (mv==2 && side==2))
  let rowLive:= if moving then outD3364 (arrT mv zT) w v 1 mv
    else outD3364 (indexT3364 side 1 qT zT) w v 1 1
  let rowTerminal:=fun sign:Nat=>if moving then outD3364 (arrT mv (.add qT (coeffT3356 sign))) w v 1 mv
    else if w==2 then outD3364 (clearT 0 side sign) w v 2 1
    else outD3364 (termSign 1) w v 1 1
  dor (dand (dlt zT qT) rowLive)
    (dor (dand (.eq zT qT) (rowTerminal 0))
      (dand (.eq zT (.succ qT)) (rowTerminal 1)))

-- Full old-core dispatcher. Inputs are decoded external slot, side,
-- physical trits w,v, and arbitrary internal parameter p. For all
-- q-linear read blocks p=source state; write blocks p=source row.
-- init and rew_boundary p is unused. Each literal branch is an
-- actual ordinal term, exact six historical actions, or source-field
-- branch of the literal original code. No BFS or source interpreter.
def oldDispatch3364(side phase slot w v:Nat):DFormula:= Id.run do
  let ret := fun d m b=>outD3364 d b v m 1
  let next := fun phase rad slot m b=>ret (st side phase rad slot) m b
  let reject:=ret (termSign 1) 1 w
  if !goodSide side v then return reject
  match phase with
  | 0 =>
    let init:=([2,0,0,1,0,0,1,0,0,1,0,0,1,0,0,1,2]:List Nat)
    return if slot<16 then next 0 0 (slot+1) 2 (init[slot]?.getD 2)
      else next 6 0 0 0 2
  | 1 => return if w==2 then next 2 1 0 2 w else reject
  | 2 => return if w==2 then next 3 15 0 2 0 else next 2 1 0 2 w
  | 3 => return if slot<14 then next 3 15 (slot+1) 2 0 else next 7 121 0 0 2
  | 4 =>
    let i:=(readSlot3364 slot).1
    return next 9 1815 (15*slot+3*i+2) 2 w
  | 5 =>
    -- p is source state, slot is accumulated five trits. This is the
    -- same literal provenance of ChooseRow3356, with finite a.
    let rid:=scale3364 972 (243*virtual side v+slot) pT
    return ret (indexT3364 side 14 qT (.mul (coeffT3356 5) rid)) 1 w
  | 6 => return if w==2 then next 1 0 0 1 w else next 6 0 0 0 w
  | 7 => return if w==2 then next 4 121 slot 1 w else next 7 121 slot 0 w
  | 8 => return if w==2 then next 5 243 slot 1 w else next 8 243 slot 0 w
  | 9 =>
    let k:=slot%15; let i:=slot/15
    return if k==0 then next 10 121 i 1 w else next 9 1815 (slot-1) 2 w
  | 10 => return if w==0 then next 9 1815 (15*slot+14) 2 w else if w==1 then next 11 121 slot 0 w else reject
  | 11 => return next 12 121 slot 0 w
  | 12 => return if w<2 then next 13 242 (2*slot+w) 2 w else reject
  | 13 =>
    let hi:=slot%2; let old:=slot/2; let (i,t):=readSlot3364 old
    let z:=2*hi+w
    return if w≥2 || z≥3 then reject else
      if i<4 then next 7 121 ((3^(i+1)-1)/2+3*t+z) 0 w
      else next 8 243 (3*t+z) 0 w
  | 14 => return next 15 75 (15*slot+3*slot+2) 2 w
  | 15 =>
    let k:=slot%15;let i:=slot/15
    return if k==0 then next 16 5 i 1 w else next 15 75 (slot-1) 2 w
  | 16 => return if w==0 then next 15 75 (15*slot+14) 2 w else if w==1 then next 17 5 slot 0 w else reject
  | 17 => return next 18 5 slot 0 w
  | 18 => return branchAction slot (fun a=>next 19 5 slot 2 (a/2))
  | 19 => return branchAction slot (fun a=>next 20 5 slot 2 (a%2))
  | 20 => return branchAction (6+slot) (fun a=>
      if a==1 then next 25 5 slot 0 w else next 21 150 (30*slot+15*(a/2)+14) a 0)
  | 21 =>
    let i:=slot/30;let mv:=2*((slot%30)/15);let k:=slot%15
    return if w==2 then (if mv==0 then next 22 75 (15*i+3*i+2) 2 w else reject)
      else if k>0 then next 21 150 (slot-1) mv w else next 23 5 i 1 w
  | 22 =>
    let k:=slot%15;let i:=slot/15
    return if k==0 then next 23 5 i 1 w else next 22 75 (slot-1) 2 w
  | 23 => return if w==0 then next 25 5 slot 0 1 else reject
  | 24 => return if slot<4 then next 14 5 (slot+1) 1 w else next 26 1 0 1 w
  | 25 => return if w==2 then next 24 5 slot 1 w else next 25 5 slot 0 w
  | 26 => return branchAction 5 (finishCase side w v)
  | _ => return reject

-- The remaining outer QueryKernel phases; arrival p encodes actual
-- source destination including q and q+1. In terminal cases only
-- source sign is returned, after scratch erase and query rewind.
def arrivalD3364(mv w v:Nat):DFormula:=
  let side:=if v==2 then (if mv==0 then 0 else 2) else 1
  dor (dand (dlt pT qT) (outD3364 (indexT3364 side 1 qT pT) w v 1 1))
    (dor (dand (.eq pT qT) (if w==2 then outD3364 (clearT 0 side 0) w v 2 1 else outD3364 (termSign 1) w v 1 1))
         (dand (.eq pT (.succ qT)) (if w==2 then outD3364 (clearT 0 side 1) w v 2 1 else outD3364 (termSign 1) w v 1 1)))
def cleanupD3364(phase side sign w v:Nat):DFormula:=
  if phase==0 then
    if w==2 then outD3364 (clearT 1 side sign) 0 v 0 1
    else outD3364 (clearT 0 side sign) w v 2 1
  else if phase==1 then
    if w != 2 then outD3364 (clearT 1 side sign) 0 v 0 1
    else if side==0 then outD3364 (termSign (if v==2 then sign else 1)) 0 v 1 1
    else outD3364 (qrewT sign) 0 v 1 0
  else if v==2 then outD3364 (termSign sign) w v 1 1
    else outD3364 (qrewT sign) w v 1 0

-- Full literal case-selection relation over actual state ordinal x
-- (var13) and physical scan w,v (vars14,15). p (var7) is the decoded
-- state/row provenance and z (var12) is only needed at finish.
def slotRad3364(phase:Nat):Nat :=
  ([0,1,1,15,121,243,0,121,243,1815,121,121,121,242,5,75,5,5,5,5,5,150,75,5,5,5,1]:List Nat)[phase]?.getD 0
def slotCount3364(phase:Nat):Nat :=
  if phase==0 then 17 else if phase==6 then 1 else slotRad3364 phase

def sourceDestGuard3364:DFormula:=
  substF (fun i=>match i with
    | 0=>zT | 1=>pT | 2=>qT | 3=>bT | 4=>eT | _=>.var 11) sourceDestD3356

def scanGuard3364(w v:Nat):DFormula:=
  dand (eqNum3101 (.var 14) w) (eqNum3101 (.var 15) v)
def paramGuard3364(phase:Nat):DFormula :=
  if phase==0 || phase==6 then eqNum3101 pT 0
  else if phase<14 then dlt pT qT else dlt pT (.mul qT (coeffT3356 972))
def oldRowCase3364(side phase slot w v:Nat):DFormula :=
  dand (.eq (.var 13) (st side phase (slotRad3364 phase) slot))
    (dand (paramGuard3364 phase)
      (dand (scanGuard3364 w v)
        (if phase==26 && goodSide side v then dand sourceDestGuard3364 (oldDispatch3364 side phase slot w v)
         else oldDispatch3364 side phase slot w v)))
def arrivalRowCase3364(mv w v:Nat):DFormula:=
  dand (.eq (.var 13) (arrT mv pT))
    (dand (dlt pT (.succ (.succ qT))) (dand (scanGuard3364 w v) (arrivalD3364 mv w v)))
def cleanupRowCase3364(phase side sign w v:Nat):DFormula:=
  dand (.eq (.var 13) (if phase<2 then clearT phase side sign else qrewT sign))
    (dand (eqNum3101 pT 0) (dand (scanGuard3364 w v) (cleanupD3364 phase side sign w v)))

-- Finite *external* phase/slot enumeration, not enumeration of q
-- source states or 972q rows. Formula generation is ordinary Lean
-- syntax production; no new arithmetic predicate or oracle.
def oldCases3364:List DFormula :=
  (List.range 3).flatMap fun side=>
    (List.range 27).flatMap fun phase=>
      (List.range (slotCount3364 phase)).flatMap fun slot=>
        (List.range 3).flatMap fun w=>
          (List.range 3).map fun v=>oldRowCase3364 side phase slot w v
def outerCases3364:List DFormula :=
  ([0,2]:List Nat).flatMap (fun mv=>
    (List.range 3).flatMap fun w=>(List.range 3).map fun v=>arrivalRowCase3364 mv w v) ++
  (List.range 2).flatMap (fun phase=>
    (List.range 3).flatMap fun side=> (List.range 2).flatMap fun sign=>
      (List.range 3).flatMap fun w=>(List.range 3).map fun v=>cleanupRowCase3364 phase side sign w v) ++
  (List.range 2).flatMap (fun sign=>
    (List.range 3).flatMap fun w=>(List.range 3).map fun v=>cleanupRowCase3364 2 0 sign w v)
def disjRows3364 : List DFormula→DFormula
  | []=>.neg (.eq .zero .zero)
  | f::fs=>dor f (disjRows3364 fs)
def literalCoreRow3364:DFormula:=disjRows3364 (oldCases3364++outerCases3364)

include P in
theorem disjRowsExact3364(ρ:A.Env)(fs:List DFormula):
    feval E ρ (disjRows3364 fs)↔∃f∈fs,feval E ρ f:=by
  induction fs with
  | nil=> simp [disjRows3364,Arithmetic.feval]
  | cons f fs ih=>
    rw [disjRows3364,Arithmetic.dor_eval,ih]
    simp

-- Guard for the original destination at finish: same historical
-- literal formula, with actual core free-variable renaming.
include P in
theorem sourceDestGuardExact3364(ρ:A.Env):
    feval E ρ sourceDestGuard3364 ↔ destRel3229 A P (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 7) (ρ 12):=by
  unfold sourceDestGuard3364
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ (fun i=>match i with
    | 0=>zT | 1=>pT | 2=>qT | 3=>bT | 4=>eT | _=>.var 11)=
      destEnv3356 A (ρ 12) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11):=by
    funext i
    rcases i with _|i
    · rfl
    rcases i with _|i
    · rfl
    rcases i with _|i
    · rfl
    rcases i with _|i
    · rfl
    rcases i with _|i <;> rfl
  rw [he,sourceDestExact3356 A P]

#print axioms disjRowsExact3364
#print axioms sourceDestGuardExact3364
#print axioms outExact3364
#print axioms sourceGuardExact3364
#print axioms branchActionExact3364
end ATG.PAResearch.D3364
