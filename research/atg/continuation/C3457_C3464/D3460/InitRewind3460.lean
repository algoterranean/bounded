import InitLast3460
namespace ATG.PAResearch.D3460
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem initTapeAt3460(query:A.α→A.α)(k l:Nat)(hl:l<k):
    initTape3452 A P query k A.zero (num M l)=num M (initWrite3444 l):=by
  induction k with
  | zero=>omega
  | succ k ih=>
    by_cases h:l=k
    · subst l;simp [initTape3452]
    · have hn:num M l≠num M k:=by intro he;exact h (numInj2981 A P he)
      simp [initTape3452,hn,ih (by omega)]
theorem initWriteRange3460(l:Nat)(hl:l<17):initWrite3444 l<3:=by
  interval_cases l <;> decide
theorem initWriteMarker3460(l:Nat)(hl:l≤15):initWrite3444 l=2↔l=0:=by
  interval_cases l <;> decide

-- One genuine rewind step on initialized scratch column. All work
-- cells and output remain unchanged; only scratch head and finite
-- phase advance. Last at left marker enters original source state0.
include P in
theorem initRewindStep3460(q0 b0 E0 R0 n T i e W F ip h k:A.α)(l a:Nat)(query:A.α→A.α)
    (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(ht:ltP A i T)(hl:l≤15)
    (ha:a<4)(hQ:query h=num M 2)
    (hFrame:SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i (A.add (num M 67) (initRewind3460 A P q0)) ip W
      (initHead3452 A P h l) (initTape3452 A P query 17))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i k) W):
    SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i) (A.add (num M 67) (if l=0 then initBoundary3460 A P q0 else initRewind3460 A P q0)) ip W
      (initHead3452 A P h (l-1)) (initTape3452 A P query 17)∧
    (M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i) j) W):=by
  let w:=initWrite3444 l
  let c:=initRewindRow3460 A P q0 w
  have hmarker:w=2↔l=0:=initWriteMarker3460 l hl
  have hd:c.d=(if l=0 then initBoundary3460 A P q0 else initRewind3460 A P q0):=by
    simp [c,initRewindRow3460,hmarker]
  have hx:=rewindBound3460 A P q0
  have hq:=ATG.PAResearch.A3393.sourcePositive A P q0 b0 E0 R0 ctx.source
  have hD:ltP A c.d (coreCnt A P q0):=by
    rw [hd];split
    · exact boundaryBound3460 A P q0 hq
    · exact hx
  have hw:w<3:=initWriteRange3460 l (by omega)
  have hc:=initRewindCore3460 A P (wrapParams A P q0 b0 E0 R0) w hw
  have hW:initTape3452 A P query 17 (num M 0) (initHead3452 A P h l (num M 0))=num M w:=by
    simpa [initHead3452,show num M 0=A.zero by rfl] using initTapeAt3460 A P query 17 l (by omega)
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  have hV:initTape3452 A P query 17 (num M 1) (initHead3452 A P h l (num M 1))=num M 2:=by
    rw [initTapeQuery3452 A P query 17 _ _ hn];simpa [initHead3452,hn] using hQ
  have hm:∀j,ltP A j (num M 2)→moveI M (initHead3452 A P h l j) (initHead3452 A P h (l-1) j) (dynMv A c j):=by
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [initHead3452,dynMv,c,initRewindRow3460,if_true]
      change moveI M (num M l) (num M (l-1)) (num M (if w=2 then 1 else 0))
      by_cases he:l=0
      · subst l;rw [if_pos (hmarker.mpr rfl)]
        exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
      · rw [if_neg (fun h=>he (hmarker.mp h))]
        refine Or.inl ⟨rfl,Or.inr ?_⟩
        rw [scEq3005 A P,←numSucc2973 A P (l-1),show l-1+1=l by omega]
    · simp only [initHead3452,dynMv,if_neg hn,c,initRewindRow3460]
      exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→
      (p=initHead3452 A P h l j→initTape3452 A P query 17 j p=dynWr A c j)∧
      (p≠initHead3452 A P h l j→initTape3452 A P query 17 j p=initTape3452 A P query 17 j p):=by
    intro j p hj hp
    refine ⟨?_,fun _=>rfl⟩
    intro he;subst p
    rcases finiteTape A P j hj with rfl|rfl
    · simpa [dynWr,c,initRewindRow3460] using hW
    · simpa [dynWr,c,initRewindRow3460,hn] using hV
  have hs:=silentCoreStep3452 A P q0 b0 E0 R0 n T i e W F ip k (initRewind3460 A P q0) (num M a) (num M w) (num M 2)
    c (initHead3452 A P h l) (initHead3452 A P h (l-1)) (initTape3452 A P query 17) (initTape3452 A P query 17)
    ctx ht hx hD (numeralLt A P a 4 ha) (numeralLt A P w 3 hw) (numeralLt A P 2 3 (by decide))
    hc rfl rfl hFrame hIp hInput hW hV hm hNew hk hOut
  rwa [hd] at hs

#print axioms initTapeAt3460
#print axioms initWriteRange3460
#print axioms initWriteMarker3460
#print axioms initRewindStep3460
end ATG.PAResearch.D3460
