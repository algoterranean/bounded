import CopySyntax3644
namespace ATG.PAResearch.D3604
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588 ATG.PAResearch.D3596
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

include P in
theorem copyAdvance3644(k x s q b n T start e W F S ip:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:PrepTable3636 A P q b e W S S (M).one (some (M).one) (num M 2) A.zero)
 (hq:ltP A S q)(hk:ltP A k x)(hTime:leP A (A.add start x) T)(hXS:leP A x s)
 (hSize:leP A (A.succ s) T)(hip:leP A ip (sc M n))
 (hStage:MarkedEchoFrame3564 A P q b n T start W s x 4)
 (hCore:CopyCore3644 A P k x q b n T start W S ip):
 CopyCore3644 A P (A.succ k) x q b n T start W S ip:=by
 let row:=A.add start k
 have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hk) hTime
 obtain ⟨hs,hI,hh0,⟨p,he,hh4⟩,hCells,hL,hData,hZero,hQuiet⟩:=hCore
 have hpx:leP A p x:=⟨k,he⟩
 have hsT:leP A s T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize
 have hp:leP A p T:=le_trans A C _ _ _ hpx (le_trans A C _ _ _ hXS hsT)
 have hpne:p≠A.zero:=by
   intro hz
   rw [hz,zero_add A C] at he
   rw [he] at hk
   exact lt_not_le A C _ _ hk (le_refl A C _)
 obtain ⟨pre,hpre⟩:=(zero_or_succ A C p).resolve_left hpne
 have hprex:ltP A pre x:=(succ_le_lt A C _ _).mp (hpre ▸ hpx)
 have hpres:=lt_le_trans A C _ _ _ hprex hXS
 have hStageOld:oneBits3346 A P W (cellAtI M q b n T start (num M 4) p):=by
   rw [hpre];exact hStage.2.1 pre hpres
 have hCell:=rowOne3588 A P q b n T start row W (num M 4) p hp hCells hStageOld
 have h0:leP A (A.succ k) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) (le_trans A C _ _ _ hXS hsT)
 have hpre':p=sc M pre:=by rw [scEq3005 A P];exact hpre
 obtain ⟨hs',hI',hh0',hc0,hKeep,hh4',hEcho,hQuiet'⟩:=actualPrepCopy3636 A P q b n T e W F row S S (M).one (M).one (A.succ k) p pre ip hTrace hTable hq hi h0 hp hip hs hI hh0 hh4 hpre' ((onePair3540 A P _ _).mpr hCell) hQuiet
 have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
 rw [hrow] at hs' hI' hh0' hc0 hKeep hh4' hEcho hQuiet'
 rw [scEq3005 A P] at hh0'
 have hsum:A.add pre (A.succ k)=x:=by rw [(C).addS,←succ_add A C,←hpre,he]
 obtain ⟨hL0,hL1⟩:=hKeep A.zero (zero_le A C _) (Ne.symm ((C).noZero k))
 refine ⟨hs',hI',hh0',⟨pre,hsum,hh4'⟩,rowCellsTrans3572 A P q b n T start row (A.add start (A.succ k)) W (num M 4) hCells hEcho,
 ⟨hL0.mp hL.1,fun hb=>hL.2 (hL1.mpr hb)⟩,?_,?_,hQuiet'⟩
 · intro v hv
   have hvk:leP A v k:=(lt_succ_le A C _ _).mp hv
   rcases (le_lt_or_eq A C _ _).mp hvk with hlt|heq
   · have hne:A.succ v≠A.succ k:=by
       intro he
       have hh:leP A (A.succ v) k:=(succ_le_lt A C _ _).mpr hlt
       rw [he] at hh
       exact lt_not_le A C _ _ (lt_self_succ A C k) hh
     have ht:leP A (A.succ v) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hlt) (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) h0)
     obtain ⟨h0,h1⟩:=hKeep _ ht hne
     exact ⟨fun hb=>(hData v hlt).1 (h0.mpr hb),h1.mp (hData v hlt).2⟩
   · subst v;exact (onePair3540 A P _ _).mp hc0
 · intro v ht hv
   have hlt:ltP A k v:=lt_trans A C _ _ _ (lt_self_succ A C _) hv
   have hne:v≠A.succ k:=fun he=>lt_not_le A C _ _ hv (he.symm ▸ le_refl A C _)
   obtain ⟨h0,h1⟩:=hKeep _ ht hne
   exact ⟨fun hb=>(hZero v ht hlt).1 (h0.mpr hb),fun hb=>(hZero v ht hlt).2 (h1.mpr hb)⟩
include P in
theorem copySeedCore3644(q b n T original start W S x ip:A.α)
 (hSeed:CopySeed3636 A P q b n T original start W S x ip):
 CopyCore3644 A P A.zero x q b n T start W S ip:=by
 obtain ⟨hs,hI,h0,hL,hZero,h4,hEcho,hQuiet⟩:=hSeed
 unfold CopyCore3644
 rw [(C).add0,←scEq3005 A P A.zero]
 exact ⟨hs,hI,h0,⟨x,(C).add0 _,h4⟩,fun _ _=>⟨Iff.rfl,Iff.rfl⟩,hL,
   fun v hv=>False.elim (not_lt_zero A C _ hv),fun v ht hv=>hZero v hv ht,hQuiet⟩
include P in
theorem actualCopySweep3644(x s q b n T start e W F S ip:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:PrepTable3636 A P q b e W S S (M).one (some (M).one) (num M 2) A.zero)
 (hq:ltP A S q)(hTime:leP A (A.add start x) T)(hXS:leP A x s)
 (hSize:leP A (A.succ s) T)(hip:leP A ip (sc M n))
 (hStage:MarkedEchoFrame3564 A P q b n T start W s x 4)
 (hInit:CopyCore3644 A P A.zero x q b n T start W S ip):
 ∀k,leP A k x→CopyCore3644 A P k x q b n T start W S ip:=by
 let ρ:=copyEnv3644 A x q b n T start W S ip
 have hb:feval E (Arithmetic.push A.zero ρ) copyD3644:=(copyExact3644 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) copyD3644):feval E (Arithmetic.push (A.succ k) ρ) copyD3644:=by
   apply (copyExact3644 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k x:=(succ_le_lt A C _ _).mp hle
   exact copyAdvance3644 A P k x s q b n T start e W F S ip hTrace hTable hq hlt hTime hXS hSize hip hStage
      ((copyExact3644 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (copyExact3644 A P _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C copyD3644 ρ hb hs k) hk
#print axioms copyAdvance3644
#print axioms copySeedCore3644
#print axioms actualCopySweep3644
end ATG.PAResearch.D3604
