import InitSweep3460
import RewindRows3460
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
theorem initLast3460(q0 b0 E0 R0 n T i e W F ip h k:A.α)(a:Nat)(query:A.α→A.α)
    (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(ht:ltP A i T)
    (ha:a<4)(hQ:query h=num M 2)
    (hFrame:SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i (A.add (num M 67) (num M 16)) ip W
      (initHead3452 A P h 16) (initTape3452 A P query 16))
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a) F)
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i k) W):
    SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i) (A.add (num M 67) (initRewind3460 A P q0)) ip W
      (initHead3452 A P h 15) (initTape3452 A P query 17)∧
    (M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i) k) W∧
    ∀j,ltP A j k→((M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i j) W↔
      (M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (sc M i) j) W):=by
  let c:=initCoreOut3444 A P q0 16
  have hd:c.d=initRewind3460 A P q0:=(rewindAddr3460 A P q0).symm
  have hx:=initOrdinalBound3452 A P q0 16 (by decide)
  have hD:ltP A c.d (coreCnt A P q0):=hd.symm ▸ rewindBound3460 A P q0
  have hc:=initCoreRow3444 A P (wrapParams A P q0 b0 E0 R0) 16 0 (by decide) (by decide)
  have hW:initTape3452 A P query 16 (num M 0) (initHead3452 A P h 16 (num M 0))=num M 0:=by
    simpa [initHead3452,show num M 0=A.zero by rfl] using initTapeBlank3452 A P query 16 16 (by omega)
  have hn:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  have hV:initTape3452 A P query 16 (num M 1) (initHead3452 A P h 16 (num M 1))=num M 2:=by
    rw [initTapeQuery3452 A P query 16 _ _ hn];simpa [initHead3452,hn] using hQ
  have hm:∀j,ltP A j (num M 2)→moveI M (initHead3452 A P h 16 j) (initHead3452 A P h 15 j) (dynMv A c j):=by
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [initHead3452,dynMv,c,initCoreOut3444,if_true,show ¬16<16 by decide,if_false]
      change moveI M (num M 16) (num M 15) A.zero
      exact Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P,←numSucc2973 A P 15])⟩
    · simp only [initHead3452,dynMv,if_neg hn,c,initCoreOut3444]
      exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
  have hNew:∀j p,ltP A j (num M 2)→leP A p T→
      (p=initHead3452 A P h 16 j→initTape3452 A P query 17 j p=dynWr A c j)∧
      (p≠initHead3452 A P h 16 j→initTape3452 A P query 17 j p=initTape3452 A P query 16 j p):=by
    intro j p hj hp
    rcases finiteTape A P j hj with rfl|rfl
    · simp only [initHead3452,dynWr,c,initCoreOut3444,if_true]
      rw [show initTape3452 A P query 17 A.zero p=(if A.zero=A.zero∧p=num M 16 then num M (initWrite3444 16) else initTape3452 A P query 16 A.zero p) from rfl]
      simp only [true_and]
      change (p=num M 16→(if p=num M 16 then num M 2 else initTape3452 A P query 16 A.zero p)=num M 2)∧
        (p≠num M 16→(if p=num M 16 then num M 2 else initTape3452 A P query 16 A.zero p)=initTape3452 A P query 16 A.zero p)
      exact ⟨fun he=>if_pos he,fun he=>if_neg he⟩
    · simp only [initHead3452,dynWr,c,initCoreOut3444,hn,if_false]
      change (p=h→initTape3452 A P query 17 (num M 1) p=num M 2)∧
        (p≠h→initTape3452 A P query 17 (num M 1) p=initTape3452 A P query 16 (num M 1) p)
      rw [initTapeQuery3452 A P query 17 _ _ hn,initTapeQuery3452 A P query 16 _ _ hn]
      exact ⟨fun he=>he.symm ▸ hQ,fun _=>rfl⟩
  have hs:=silentCoreStep3452 A P q0 b0 E0 R0 n T i e W F ip k (num M 16) (num M a) (num M 0) (num M 2)
    c (initHead3452 A P h 16) (initHead3452 A P h 15) (initTape3452 A P query 16) (initTape3452 A P query 17)
    ctx ht hx hD (numeralLt A P a 4 ha) (numeralLt A P 0 3 (by decide)) (numeralLt A P 2 3 (by decide))
    hc rfl rfl hFrame hIp hInput hW hV hm hNew hk hOut
  rwa [hd] at hs
#print axioms initLast3460
end ATG.PAResearch.D3460
