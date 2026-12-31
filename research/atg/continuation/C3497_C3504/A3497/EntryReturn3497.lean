import PostReply3497
import VirtualPA3444
import FrozenBridge3468
import GridRead3452
namespace ATG.PAResearch.A3497
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.Z3395 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.D3436 ATG.PAResearch.D3444
open ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3455
open ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

open ATG.PAResearch.Z3475 ATG.PAResearch.Z3483 ATG.PAResearch.A3481 ATG.PAResearch.A3489 ATG.PAResearch.D3452

open ATG.PAResearch.D3468
variable(D:CleanData3489 A P)

-- TerminalPhysical supplies the selected actual clear_find row. It
-- need only identify the two live tapes; no assumed same function off
-- the physical two-work domain.
include P in
theorem findEntry3497(i:A.α)(V:A.α→A.α→A.α)
 (h0:∀p,V A.zero p=D.V p)
 (h1:∀p,V (num M 1) p=ClearV A P D.mx D.K D.U D.r D.a D.B (num M 1) p)
 (hf:SFrame A P (cq3489 A P D) (cb3489 A P D) D.n D.T i
  (A.add (num M 67) (affineI3356 A P (1018433,58+2*D.side.val+D.sg) D.q0)) (A.succ D.n) D.W
  (cursorHeads3468 A (A.succ A.zero) D.h) V)
 (ho:(M).bit (sOutLen M (cq3489 A P D) (cb3489 A P D) D.n D.T i D.out) D.W):
 FindFrame3489 A P D i (A.succ A.zero):=by
 refine ⟨⟨hf.1,hf.2.1,?_⟩,ho⟩
 intro j hj
 obtain ⟨hh,hhead,hcells⟩:=hf.2.2 j hj
 refine ⟨hh,hhead,?_⟩
 intro p hp
 rcases finiteTape A P j hj with rfl|rfl
 · simpa [fv3489,fullV3489,h0] using hcells p hp
 · simpa [fv3489,fullV3489,nOneNe A P,h1] using hcells p hp

-- Exact relative query head and side are tracked by VirtualSide3444;
-- left may directly return, all non-left heads have a predecessor
-- relative to the left marker.
def cleanupElapsed3497(L h:A.α):A.α:=A.add (A.succ (A.add L L)) (A.succ h)
include P in
theorem cleanupElapsedEq3497(start L h:A.α):
 A.add start (cleanupElapsed3497 A L h)=A.add (cleanTime3489 A start L) (A.succ h):=by
 unfold cleanupElapsed3497 cleanTime3489
 rw [←add_assoc A C]
 congr 1
 rw [(C).addS,succ_add A C,add_assoc A C]

include P in
theorem cleanupFromEntry3497(start L h:A.α)
 (hSide:VirtualSide3444 A (A.add D.K D.a) h D.side.val)
 (hphys:D.h=A.add (A.succ D.mx) h)
 (hf:FindFrame3489 A P D start (A.succ A.zero))
 (hend:leP A (A.add start (cleanupElapsed3497 A L h)) D.T)
 (hleft:D.V A.zero=num M 2)(hright:D.V (A.succ L)=num M 2)
 (hbin:∀p,ltP A A.zero p→ltP A p (A.succ L)→D.V p=A.zero∨D.V p=num M 1)
 (hblank:∀p,ltP A (A.succ L) p→D.V p=A.zero)(hr:leP A D.r D.mx):
 Returned3481 A P (cq3489 A P D) (cb3489 A P D) D.n D.T
   (A.add start (cleanupElapsed3497 A L h)) D.mx D.K D.U D.r D.a D.B D.out D.W D.sg ∧
 (∀j,ltP A j D.out→((M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T start j) D.W↔
   (M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T (A.add start (cleanupElapsed3497 A L h)) j) D.W)):=by
 rw [cleanupElapsedEq3497 A P] at hend ⊢
 rcases hSide with ⟨hs,rfl⟩|⟨hs,hpos,hb⟩|⟨hs,rfl⟩
 · rw [(C).addS,(C).add0] at hend ⊢
   rw [(C).add0] at hphys
   exact leftCleanupReturn3489 A P D start L hend hf hleft hright hbin hblank hr hs hphys
 · obtain ⟨J,hJ⟩:=(zero_or_succ A C h).resolve_left (fun he=>not_lt_zero A C _ (he ▸ hpos))
   subst h
   have hh:leP A J (A.add D.K D.a):=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hb
   rw [(C).addS] at hphys
   have he:A.add (cleanTime3489 A start L) (A.succ (A.succ J))=
     originReturnTime3481 A (cleanTime3489 A start L) J:=by
     unfold originReturnTime3481 qrewTime3481
     rw [(C).addS,(C).addS,succ_add A C]
   rw [he] at hend ⊢
   exact nonleftCleanupReturn3489 A P D start L J hend hf hleft hright hbin hblank hr hh (by omega) hphys
 · rw [(C).addS] at hphys
   have he:A.add (cleanTime3489 A start L) (A.succ (A.succ (A.add D.K D.a)))=
     originReturnTime3481 A (cleanTime3489 A start L) (A.add D.K D.a):=by
     unfold originReturnTime3481 qrewTime3481
     rw [(C).addS,(C).addS,succ_add A C]
   rw [he] at hend ⊢
   exact nonleftCleanupReturn3489 A P D start L _ hend hf hleft hright hbin hblank hr (L2525.le_refl A C _) (by omega) hphys

include P in
theorem matchedEntryReturn3497(start h sq sb sn sT si sW cols:A.α)
 (hg:GridMatches3452 A P sq sb sn sT si sW cols D.V)
 (hSide:VirtualSide3444 A (A.add D.K D.a) h D.side.val)(hphys:D.h=A.add (A.succ D.mx) h)
 (hf:FindFrame3489 A P D start (A.succ A.zero))
 (hend:leP A (A.add start (cleanupElapsed3497 A (A.mul (num M 15) cols) h)) D.T)
 (hr:leP A D.r D.mx):
 Returned3481 A P (cq3489 A P D) (cb3489 A P D) D.n D.T
  (A.add start (cleanupElapsed3497 A (A.mul (num M 15) cols) h)) D.mx D.K D.U D.r D.a D.B D.out D.W D.sg∧
 (∀j,ltP A j D.out→((M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T start j) D.W↔
  (M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T
    (A.add start (cleanupElapsed3497 A (A.mul (num M 15) cols) h)) j) D.W)):=by
 exact cleanupFromEntry3497 A P D start _ h hSide hphys hf hend hg.1 hg.2.1
   (fun p hp ht=>gridInteriorBinary3452 A P sq sb sn sT si sW cols p D.V hg hp ht) hg.2.2.2 hr

#print axioms findEntry3497
#print axioms cleanupElapsedEq3497
#print axioms cleanupFromEntry3497
#print axioms matchedEntryReturn3497
end ATG.PAResearch.A3497
