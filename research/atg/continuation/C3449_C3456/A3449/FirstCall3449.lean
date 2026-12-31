import CallInduct3449
import SealWipe3449
import AppendFirst3449
import ClearRead3455
namespace ATG.PAResearch.A3449
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

















-- Generic literal query rewind after a sealed arbitrary internal append.
include P in
theorem actualCallExit(ρ:A.Env)(q b n T start e W F mx r a B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hr:leP A r mx)
 (hEnd:ltP A (A.add start (A.add n a)) T)
 (hf:ClearFrame A P q b n T start (num M 22) (A.succ n) (A.add (A.succ mx) (A.add n a)) mx n F r a B A.zero W):
 ClearFrame A P q b n T (A.succ (A.add start (A.add n a))) (num M 23) (A.succ n) (A.succ mx) mx n F r a B A.zero W:=
 callExit A P ρ q b n T start e W F mx r a B (A.add n a) ctx hEnd
   (fun p hp=>clearMergedData3455 A P mx n F r a B p hr hp)
   (clearQueryMarker3455 A P mx n F r a B hr) hf

-- Twenty PUT and scratch-stroke transitions, seal, two wipe steps,
-- then n+15 data rewinds, left-marker exit and core-entry dispatch.
noncomputable def firstCallTime(start n:A.α):A.α:=
 A.succ (A.succ (A.add (rowPlus A P start 23) (A.add n (num M 15))))

include P in
theorem wipeStartHead(mx n:A.α):A.add (appendBase3447 A mx n) (num M 14)=A.add (A.succ mx) (A.add n (num M 15)):=by
 unfold appendBase3447 queryBase3431
 rw [add_assoc A C,numSucc2973 A P 14,(C).addS,(C).addS,succ_add A C]
include P in
theorem callPay(start n T:A.α)(h:leP A (firstCallTime A P start n) T):
 leP A (rowPlus A P start 23) T∧ltP A (A.add (rowPlus A P start 23) (A.add n (num M 15))) T∧
 ltP A (A.succ (A.add (rowPlus A P start 23) (A.add n (num M 15)))) T:=by
 have hl:ltP A (A.succ (A.add (rowPlus A P start 23) (A.add n (num M 15)))) T:=(succ_le_lt A C _ _).mp h
 have hm:=lt_trans A C _ _ _ (lt_self_succ A C _) hl
 exact ⟨le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hm),hm,hl⟩

include P in
theorem actualFirstCall(ρ:A.Env)(q b n T start e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hmx:leP A (num M 1) mx)
 (hEnd:leP A (firstCallTime A P start n) T)
 (hf:CountFrame A P q b n T start (num M 28) (A.succ n) (num M 2) (appendBase3447 A mx n) mx n F (num M 1) (num M 1) A.zero W):
 ∃B,(M).length B=A.succ (num M 15)∧(M).bit (num M 15) B∧FirstBits A P B∧
 ClearFrame A P q b n T (firstCallTime A P start n) (num M 67) (A.succ n) (A.succ mx) mx n F (num M 1) (num M 15) B A.zero W:=by
 obtain ⟨h23,hback,hcall⟩:=callPay A P start n T hEnd
 obtain ⟨B,hl,hmark,hB,h20⟩:=markedFirstAppend A P ρ q b n T start e W F mx ctx hmx (rowPlusLe A P start T 20 23 (by decide) h23) hf
 have hb:(M).bit (num M 14) B:=(hB 14 (by decide)).mpr (by decide)
 have h21:=firstSeal A P ρ q b n T (rowPlus A P start 20) e W F mx B ctx (rowPlusLt A P start T 20 23 (by decide) h23) hmx h20
 rw [rowPlusSucc A P] at h21
 have h22:=firstWipe A P ρ q b n T (rowPlus A P start 21) e W F mx B ctx (rowPlusLt A P start T 21 23 (by decide) h23) hb h21
 rw [rowPlusSucc A P] at h22
 have h23f:=wipeOrigin A P ρ q b n T (rowPlus A P start 22) e W F mx B ctx (rowPlusLt A P start T 22 23 (by decide) h23) hb h22
 rw [rowPlusSucc A P,wipeStartHead A P] at h23f
 have hr(p:A.α)(hp:ltP A p (A.add n (num M 15))):ClearV A P mx n F (num M 1) (num M 15) B (num M 1) (A.add (queryBase3431 A mx) p)=A.zero∨ClearV A P mx n F (num M 1) (num M 15) B (num M 1) (A.add (queryBase3431 A mx) p)=num M 1:=by
   exact clearMergedData3455 A P mx n F (num M 1) (num M 15) B p hmx hp
 have hm:=clearQueryMarker3455 A P mx n F (num M 1) (num M 15) B hmx
 have hbackf:=callExit A P ρ q b n T (rowPlus A P start 23) e W F mx (num M 1) (num M 15) B (A.add n (num M 15)) ctx hback hr hm h23f
 have hcore:=actualCoreEntry A P ρ q b n T _ e W F mx (num M 1) (num M 15) B ctx hcall hm hbackf
 rw [scEq3005 A P] at hcore
 exact ⟨B,hl,hmark,hB,hcore⟩
#print axioms actualCallExit
#print axioms wipeStartHead
#print axioms callPay
#print axioms actualFirstCall
end ATG.PAResearch.A3449
