import RestoreSpent3626
namespace ATG.PAResearch.L3642
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482 ATG.PAResearch.L3490 ATG.PAResearch.L3514 ATG.PAResearch.L3522 ATG.PAResearch.L3530 ATG.PAResearch.L3538 ATG.PAResearch.L3402
open ATG.PAResearch.L3498 ATG.PAResearch.L3506 ATG.PAResearch.L3418
open ATG.PAResearch.L3346 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
open Arithmetic (feval teval)

open ATG.PAResearch.L3354 ATG.PAResearch.L3346 ATG.PAResearch.L3626
local notation "S" => num M 15
local notation "B" => num M 17
include P in
theorem restoreAt3642(s q b n T start e W F:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:RestoreTable3346 A P q b e W)
    (hq:ltP A S q)(hEnd:leP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hBase:RestoreCore3346 A P A.zero s q b n T start W)(k:A.α)(hk:leP A k s):
    RestoreCore3346 A P k s q b n T start W:=by
  let ρ:=restoreBaseEnv3346 A s q b n T start W
  have hb:feval E (Arithmetic.push A.zero ρ) restoreD3346:=
    (restoreExact3346 A P _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) restoreD3346):
      feval E (Arithmetic.push (A.succ k) ρ) restoreD3346:=by
    apply (restoreExact3346 A P _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact restoreAdvance3346 A P k s q b n T start e W F hTrace hTable hq hlt hi hSize
      ((restoreExact3346 A P _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  exact (restoreExact3346 A P _ _ _ _ _ _ _ _).mp (expanded_induction A C restoreD3346 ρ hb hs k) hk

include P in
theorem restoreBackAt3642(s q b n T start e W F exit:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:BackTable3354 A P q b e W exit)
    (hq:ltP A B q)(hEnd:leP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hBase:BackCore3354 A P A.zero s q b n T start W)(k:A.α)(hk:leP A k s):
    BackCore3354 A P k s q b n T start W:=by
  let ρ:=restoreBaseEnv3346 A s q b n T start W
  have hb:feval E (Arithmetic.push A.zero ρ) backD3354:=
    (backExact3354 A P _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) backD3354):
      feval E (Arithmetic.push (A.succ k) ρ) backD3354:=by
    apply (backExact3354 A P _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact backAdvance3354 A P k s q b n T start e W F exit hTrace hTable hq hlt hi hSize
      ((backExact3354 A P _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  exact (backExact3354 A P _ _ _ _ _ _ _ _).mp (expanded_induction A C backD3354 ρ hb hs k) hk


include P in
theorem restoreCoverage3642(raw:List Bool)(q b:Nat)(hq:19≤q)
 (n T start W F total:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hForward:StdRestore3362 raw q b)(hBack:StdBack3362 raw q b)
 (hEnd:leP A (A.succ (A.add (A.succ (A.add start total)) total)) T)
 (hSize:leP A (A.succ total) T)
 (hBase:RestoreCore3346 A P A.zero total (N q) (N b) n T start W):
 ∀t,leP A start t→ltP A t (A.succ (A.add (A.succ (A.add start total)) total))→
 StateIn3514 A P (N q) (N b) n T t W [15,17]:=by
 have hRankE:Eval M (fun i=>if i=0 then N q else N b) (fun _=>W) rankFormula:=by
   have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
 have hRank:RankLocal3229 A P (N q) (N b) W:=(rankExact3229 A P _ _ _).mp hRankE
 let f:=embeddedRestore3362 A P raw W q b hq hRank hForward
 let g:=embeddedBack3362 A P raw W q b hq hRank hBack
 let mid:=A.succ (A.add start total)
 have hr:leP A mid T:=le_trans A C _ _ _ (add_ge_left A mid total)
   (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C (A.add mid total))) hEnd)
 have hR:ltP A (A.add start total) T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) hr
 intro t ht hL
 by_cases hl:ltP A t mid
 · obtain ⟨k,hk⟩:=ht
   have hK:leP A k total:=by
     have h:leP A t (A.add start total):=(lt_succ_le A C _ _).mp hl
     rw [←hk] at h;exact add_le_cancel_left A C _ _ _ h
   have hF:=restoreAt3642 A P total (N q) (N b) n T start (embedWord2973 A raw) W F hTrace f (numLt3362 A P 15 q (by omega)) (lt_le A _ _ hR) hSize hBase k hK
   exact ⟨15,by simp,hk ▸ hF.1⟩
 · have hle:leP A mid t:=not_lt_le A C _ _ hl
   obtain ⟨k,hk⟩:=hle
   have hK:leP A k total:=by
     have h:leP A t (A.add mid total):=(lt_succ_le A C _ _).mp hL
     rw [←hk] at h;exact add_le_cancel_left A C _ _ _ h
   obtain ⟨hS,hH,hSlots,hL',hR'⟩:=restoreExit3346 A P total (N q) (N b) n T start (embedWord2973 A raw) W F hTrace f
      (numLt3362 A P 15 q (by omega)) hR hSize hBase
   have hInit:BackCore3354 A P A.zero total (N q) (N b) n T mid W:=by
     refine ⟨total,zero_add A C _,?_⟩;rw [(C).add0];exact ⟨hS,hH,hSlots,hL',hR'⟩
   have hT:leP A (A.add mid total) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hEnd
   obtain ⟨x,hx,hSt,_,_⟩:=restoreBackAt3642 A P total (N q) (N b) n T mid (embedWord2973 A raw) W F (N 19) hTrace g
      (numLt3362 A P 17 q (by omega)) hT hSize hInit k hK
   exact ⟨17,by simp,hk ▸ hSt⟩

include P in
theorem restoreQuiet3642(raw:List Bool)(q b j:Nat)(hq:19≤q)(hj:j<5)
 (n T start W F total h:A.α)
 (hTrace:PrefixGood3253 A P (N q) (N b) n T T (embedWord2973 A raw) W F)
 (hForward:StdRestore3362 raw q b)(hBack:StdBack3362 raw q b)
 (hEnd:leP A (A.succ (A.add (A.succ (A.add start total)) total)) T)
 (hSize:leP A (A.succ total) T)
 (hBase:RestoreCore3346 A P A.zero total (N q) (N b) n T start W)
 (ho:leP A h T)(hHead:(M).bit (headAtI M (N q) (N b) n T start (N j) h) W)
 (hQuiet:∀s∈([15,17]:List Nat),StdQuietTape3538 raw q b s j true):
 QuietFrame3538 A P (N q) (N b) n T start (A.succ (A.add (A.succ (A.add start total)) total)) W h j true:=by
 have hL:leP A start (A.succ (A.add (A.succ (A.add start total)) total)):=by
   exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _))
     (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))))
 exact quietByCoverage3578 A P raw q b j hj [15,17] n T start _ W F h hTrace hEnd hL ho
   (restoreCoverage3642 A P raw q b hq n T start W F total hTrace hForward hBack hEnd hSize hBase)
   (fun s hs=>by simp at hs;rcases hs with h|h <;> omega) hQuiet hHead

include P in
theorem spentRestoreCore3642(q b n T start W total:A.α)
 (hState:(M).bit (stateAtI M q b n T start (N 15)) W)
 (hHead:(M).bit (headAtI M q b n T start (N 4) (sc M A.zero)) W)
 (hCap:CapTape3522 A P q b n T start W total A.zero):
 RestoreCore3346 A P A.zero total q b n T start W:=by
  unfold RestoreCore3346
  rw [(C).add0]
  refine ⟨hState,by rw [←scEq3005 A P];exact hHead,?_,?_,?_,?_⟩
  · intro p hp;exact False.elim (lt_not_le A C _ _ hp (zero_le A C _))
  · intro p _ hp
    have h0:ltP A A.zero (A.succ p):=succ_pos A C p
    have hB:leP A (A.succ p) total:=(succ_le_lt A C _ _).mpr hp
    have hTr:pairAtI M W (cellAtI M q b n T start (N 4) (A.succ p)) (N 0):=(hCap.2.2 _ h0 hB).2 h0
    exact (((payloadPair3506 A P W (cellAtI M q b n T start (N 4) (A.succ p)) false).mp hTr).1)
  · exact pairTwoBits3410 A P _ _ hCap.1
  · rw [←scEq3005 A P];exact pairTwoBits3410 A P _ _ hCap.2.1

#print axioms spentRestoreCore3642
#print axioms restoreAt3642
#print axioms restoreBackAt3642
#print axioms restoreCoverage3642
#print axioms restoreQuiet3642

include P in
theorem restoredQuiet3642(q b n T i r W total:A.α)
 (h:QuietCells3538 A P q b n T i r W (N 4))
 (hSize:leP A (A.succ total) T)
 (hRestored:Restored3354 A P q b n T i total W):
 Restored3354 A P q b n T r total W:=by
 refine ⟨?_,?_,?_⟩
 · intro p hp
   have hP:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
     (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize)
   have hK:=h (A.succ p) hP
   exact ⟨fun he=>(hRestored.1 p hp).1 (hK.1.mpr he),hK.2.mp (hRestored.1 p hp).2⟩
 · have hK:=h A.zero (zero_le A C _)
   exact ⟨hK.1.mp hRestored.2.1.1,fun he=>hRestored.2.1.2 (hK.2.mpr he)⟩
 · have hK:=h (A.succ total) hSize
   exact ⟨hK.1.mp hRestored.2.2.1,fun he=>hRestored.2.2.2 (hK.2.mpr he)⟩
#print axioms restoredQuiet3642
end ATG.PAResearch.L3642
