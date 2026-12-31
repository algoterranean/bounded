import QueryRewAll3481
namespace ATG.PAResearch.A3481
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.A3377 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The exact wrapped terminal routing, *after* the true physical
-- cleanup/query-left-marker stage: sign 0 (source YES) emits output0
-- and returns state13. Sign 1 (source NO) emits nothing and enters24.
def Returned3481(q b n T row mx K U r a B out W:A.α)(sg:Nat):Prop:=
 if sg=0 then
   ClearFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K U r a B (A.succ out) W∧
     ¬(M).bit (sOutBit M q b n T row out) W
 else ClearFrame A P q b n T row (num M 24) (A.succ n) (A.succ mx) mx K U r a B out W

include P in
theorem qrewMarkerReturn3481(q0 b0 E0 R0 n T i e W F mx K U r a B out:A.α)(sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hsg:sg<2)(ht:ltP A i T)(ho:leP A out T)(hr:leP A r mx)
 (hf:ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
  (qrewState3481 A P q0 sg) (A.succ n) (A.succ mx) mx K U r a B out W):
 Returned3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i)
    mx K U r a B out W sg:=by
 let H:=CountH A A.zero (A.succ mx)
 let V:=ClearV A P mx K U r a B
 have hmark:=clearQueryMarker3455 A P mx K U r a B hr
 have hs:=actualRewindReturn3444 A P q0 b0 E0 R0 n T i e W F (A.succ n) out sg 3 0 H V
   ctx.source ctx.bits ctx.rank ctx.body ht hsg (by decide) (by decide) hf.1
   (by rw [scEq3005 A P];exact le_refl A C _)
   (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩))
   (by simp [H,V,CountH,ClearV,show num M 0=A.zero by rfl])
   (by simpa [H,V,CountH,nOneNe A P] using hmark) ho hf.2
 dsimp at hs
 rw [scEq3005 A P] at hs
 unfold Returned3481
 by_cases h:sg=0
 · simp only [if_pos h] at hs ⊢
   rw [scEq3005 A P] at hs
   exact ⟨⟨hs.1,hs.2.1.2.1⟩,hs.2.1.2.2⟩
 · simp only [if_neg h] at hs ⊢
   exact ⟨hs.1,hs.2.1⟩

def qrewTime3481(start L:A.α):A.α:=A.succ (A.add start L)
include P in
theorem actualQrewReturn3481(q0 b0 E0 R0 n T start e W F mx K U r a B out L:A.α)(sg:Nat)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(hsg:sg<2)(hEnd:leP A (qrewTime3481 A start L) T)
 (ho:leP A out T)(hr:leP A r mx)(hL:leP A L (A.add K a))
 (hf:ClearFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start
  (qrewState3481 A P q0 sg) (A.succ n) (A.add (A.succ mx) L) mx K U r a B out W):
 Returned3481 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (qrewTime3481 A start L)
    mx K U r a B out W sg∧
 (∀j,ltP A j out→((M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start j) W↔
   (M).bit (sOutBit M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (qrewTime3481 A start L) j) W)):=by
 have hlt:ltP A (A.add start L) T:=(succ_le_lt A C _ _).mp hEnd
 have hm:=qrewMarkerFrame3481 A P q0 b0 E0 R0 n T start e W F mx K U r a B out L sg ctx hsg (lt_le A _ _ hlt) ho hr hL hf
 refine ⟨qrewMarkerReturn3481 A P q0 b0 E0 R0 n T (A.add start L) e W F mx K U r a B out sg ctx hsg hlt ho hr hm,?_⟩
 have hp:leP A (A.add start (A.succ L)) T:=by rw [(C).addS];exact hEnd
 obtain ⟨_,_,_,_,hbits⟩:=outputPrefixEnd3463 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T start out W
    (A.succ L) e F ctx.body hp ho hf.2
 rw [(C).addS] at hbits
 exact hbits

-- Independent supplied marked-concat bits may now be used on the YES
-- branch to obtain the actual next-round ReboundFrame.
include P in
theorem returnZeroRebound3481(q b n T row mx K U r a B J out W:A.α)
 (hr:leP A r mx)
 (hOld:∀i,ltP A i K→((M).bit i J↔(M).bit i U))
 (hNew:∀i,ltP A i a→((M).bit (A.add K i) J↔(M).bit i B))
 (h:Returned3481 A P q b n T row mx K U r a B out W 0):
 ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx (A.add K a) J r (A.succ out) W∧
   ¬(M).bit (sOutBit M q b n T row out) W:=by
 unfold Returned3481 at h
 simp only [if_pos rfl] at h
 exact ⟨(rebindClearFrame3455 A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K U r a B J (A.succ out) W hr hOld hNew).mp h.1,h.2⟩

#print axioms qrewMarkerReturn3481
#print axioms actualQrewReturn3481
#print axioms returnZeroRebound3481
end ATG.PAResearch.A3481
