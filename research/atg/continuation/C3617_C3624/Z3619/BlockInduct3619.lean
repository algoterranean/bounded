import BlockFrames3611
namespace ATG.PAResearch.Z3619
open ATG.PAResearch.Z3611
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta feval push)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C


include P in
theorem blockInternalInduct3619(q b n T start W ip oa oc S N:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3378 A P q b n T start (num M 229) ip W H V)
 (hShape:shapeI2997 M q b n T start W)
 (hz:beta E oa oc (A.mul A.zero (num M 36))=A.zero)
 (hH3:H (num M 3)=A.succ A.zero)(hH4:H (num M 4)=A.succ S)
 (hStep:∀k,ltP A k N→
   Frame3378 A P q b n T (blockNow3611 A start k (beta E oa oc (A.mul k (num M 36)))) (num M 229) ip W
     (blockHeads3611 A P H S k (beta E oa oc (A.mul k (num M 36)))) V→
   Frame3378 A P q b n T (blockNow3611 A start (A.succ k) (beta E oa oc (A.mul (A.succ k) (num M 36)))) (num M 229) ip W
     (blockHeads3611 A P H S (A.succ k) (beta E oa oc (A.mul (A.succ k) (num M 36)))) V):
 Frame3378 A P q b n T (blockNow3611 A start N (beta E oa oc (A.mul N (num M 36)))) (num M 229) ip W
  (blockHeads3611 A P H S N (beta E oa oc (A.mul N (num M 36)))) V:=by
 let ρ:=blockEnv3611 A N q b n T start W ip oa oc S
 have hHead: blockHeads3611 A P H S A.zero A.zero=H:=by
   unfold blockHeads3611
   rw [(C).add0,←hH3,pairHeadNoop3587 A P,←hH4,pairHeadNoop3587 A P]
 have h0:Frame3378 A P q b n T (blockNow3611 A start A.zero A.zero) (num M 229) ip W (blockHeads3611 A P H S A.zero A.zero) V:=by
   rw [blockNow3611,(C).add0,(C).add0,hHead];exact hBase
 have hInit:feval E (Arithmetic.push A.zero ρ) blockGuardD3611:=
   (blockGuardExact3611 A P N q b n T start W ip oa oc S A.zero).mpr (fun _=>⟨A.zero,blockRepack3611 A P q b n T start W ip oa oc S A.zero A.zero H V hz.symm hBase h0⟩)
 have hInd(k:A.α)(h:feval E (Arithmetic.push k ρ) blockGuardD3611):feval E (Arithmetic.push (A.succ k) ρ) blockGuardD3611:=by
   apply (blockGuardExact3611 A P N q b n T start W ip oa oc S (A.succ k)).mpr
   intro hk
   have hlt:ltP A k N:=(succ_le_lt A C _ _).mp hk
   obtain ⟨c,hp⟩:=(blockGuardExact3611 A P N q b n T start W ip oa oc S k).mp h (lt_le A _ _ hlt)
   have hc:=hp.1
   subst c
   have hfp:=blockReify3611 A P N q b n T start W ip oa oc S k (beta E oa oc (A.mul k (num M 36))) H V hBase hShape hp
   have hh:=hStep k hlt hfp
   exact ⟨beta E oa oc (A.mul (A.succ k) (num M 36)),blockRepack3611 A P q b n T start W ip oa oc S (A.succ k) (beta E oa oc (A.mul (A.succ k) (num M 36))) H V rfl hBase hh⟩
 obtain ⟨c,hp⟩:=(blockGuardExact3611 A P N q b n T start W ip oa oc S N).mp
   (expanded_induction A C blockGuardD3611 ρ hInit hInd N) (le_refl A C _)
 have hc:=hp.1
 subst c
 exact blockReify3611 A P N q b n T start W ip oa oc S N (beta E oa oc (A.mul N (num M 36))) H V hBase hShape hp
#print axioms blockInternalInduct3619
end ATG.PAResearch.Z3619
