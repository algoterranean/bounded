import CoreSilent3452
namespace ATG.PAResearch.D3452
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def initHead3452(h:A.α)(slot:Nat)(j:A.α):A.α:=
  if j=A.zero then num M slot else h
noncomputable def initTape3452(query:A.α→A.α):Nat→A.α→A.α→A.α
 | 0=>fun j p=>if j=A.zero then A.zero else query p
 | k+1=>fun j p=>if j=A.zero∧p=num M k then num M (initWrite3444 k) else initTape3452 query k j p

include P in
theorem initTapeBlank3452(query:A.α→A.α)(k l:Nat)(hl:k≤l):
    initTape3452 A P query k A.zero (num M l)=A.zero:=by
  induction k with
  | zero=>simp [initTape3452]
  | succ k ih=>
    have hn:num M l≠num M k:=by intro he;have hh:=numInj2981 A P he;omega
    simp [initTape3452,hn,ih (by omega)]
include P in
theorem initTapeQuery3452(query:A.α→A.α)(k:Nat)(j p:A.α)(hj:j≠A.zero):
    initTape3452 A P query k j p=query p:=by
  induction k with
  | zero=>simp [initTape3452,hj]
  | succ k ih=>simp [initTape3452,hj,ih]

include P in
theorem initOrdinalBound3452(q:A.α)(slot:Nat)(hl:slot<17):
    ltP A (num M slot) (coreCnt A P q):=by
  rw [←initOrdinal3444 A P q slot]
  exact shapeAddressBound A P q _ (.old 0 0 slot A.zero) (oldOrdinalExact3444 A P q A.zero 0 0 slot ⟨hl,rfl⟩)

-- Every actual selected slot 0..15, given the concrete current partial
-- initialization frame, takes precisely one actual historical step to
-- next slot, writes literal initializer trit, advances work0 and keeps
-- work1 and actual output unchanged.
include P in
theorem initMicro3452(q0 b0 E0 R0 n T i e W F ip h k:A.α)(slot a:Nat)(query:A.α→A.α)
    (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(ht:ltP A i T)
    (hl:slot<16)(ha:a<4)(hQ:query h=num M 2)
    (hFrame:SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
      (A.add (num M 67) (num M slot)) ip W (initHead3452 A P h slot) (initTape3452 A P query slot))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i k) W):
    SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i)
      (A.add (num M 67) (num M (slot+1))) ip W (initHead3452 A P h (slot+1)) (initTape3452 A P query (slot+1))∧
    (M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i) j) W):=by
  let c:=initCoreOut3444 A P q0 slot
  have hd:c.d=num M (slot+1):=by simp [c,initCoreOut3444,hl]
  have hx:=initOrdinalBound3452 A P q0 slot (by omega)
  have hD:ltP A c.d (coreCnt A P q0):=hd.symm ▸ initOrdinalBound3452 A P q0 (slot+1) (by omega)
  have hc:=initCoreRow3444 A P (wrapParams A P q0 b0 E0 R0) slot 0 (by omega) (by decide)
  have hW:initTape3452 A P query slot (num M 0) (initHead3452 A P h slot (num M 0))=num M 0:=by
    simpa [initHead3452,show num M 0=A.zero by rfl] using initTapeBlank3452 A P query slot slot (by omega)
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  have hV:initTape3452 A P query slot (num M 1) (initHead3452 A P h slot (num M 1))=num M 2:=by
    rw [initTapeQuery3452 A P query slot _ _ hn];simpa [initHead3452,hn] using hQ
  have hm:∀j,ltP A j (num M 2)→moveI M (initHead3452 A P h slot j) (initHead3452 A P h (slot+1) j) (dynMv A c j):=by
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [initHead3452,dynMv,if_pos rfl,c,initCoreOut3444,if_pos hl]
      exact Or.inr (Or.inr ⟨rfl,by rw [numSucc2973 A P,scEq3005 A P];simp⟩)
    · simp only [initHead3452,dynMv,if_neg hn,c,initCoreOut3444]
      exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→
      (p=initHead3452 A P h slot j→initTape3452 A P query (slot+1) j p=dynWr A c j)∧
      (p≠initHead3452 A P h slot j→initTape3452 A P query (slot+1) j p=initTape3452 A P query slot j p):=by
    intro j p hj hp
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [initHead3452,dynWr,if_pos rfl,c,initCoreOut3444,initTape3452,true_and]
      exact ⟨fun he=>if_pos he,fun he=>if_neg he⟩
    · simp only [initHead3452,dynWr,if_neg hn,c,initCoreOut3444,initTape3452,hn,false_and,if_false]
      exact ⟨fun he=>by rw [he,initTapeQuery3452 A P query slot _ _ hn,hQ],fun _=>trivial⟩
  have hStep:=silentCoreStep3452 A P q0 b0 E0 R0 n T i e W F ip k (num M slot) (num M a) (num M 0) (num M 2)
    c (initHead3452 A P h slot) (initHead3452 A P h (slot+1)) (initTape3452 A P query slot) (initTape3452 A P query (slot+1))
    ctx ht hx hD (numeralLt A P a 4 ha) (numeralLt A P 0 3 (by decide)) (numeralLt A P 2 3 (by decide))
    hc rfl rfl hFrame hIp hInput hW hV hm hNew hk hOut
  rwa [hd] at hStep

#print axioms initTapeBlank3452
#print axioms initTapeQuery3452
#print axioms initOrdinalBound3452
#print axioms initMicro3452
end ATG.PAResearch.D3452
