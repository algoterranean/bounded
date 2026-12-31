import SearchFirst3412
import SearchKeep3404
import TapeStableSyntax3394
namespace ATG.PAResearch.D3412
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3253 ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404 ATG.PAResearch.L3394 ATG.PAResearch.L3245
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Free [k,s,z,base,width,W], then bound offset at var0.
def tailEqD3412:DFormula:=.imp (dle (.var 0) (.var 1)) (.all
  (.imp (dlt (.var 0) (.var 5))
    (iffD3394 (bitD (.var 6) (rowAddrT3245 (.var 4) (.var 5) (.var 3) (.var 0)))
      (bitD (.var 6) (rowAddrT3245 (.var 4) (.var 5) (.add (.var 3) (.var 1)) (.var 0))))))
def tailEnv3412(s z base width W:A.α):A.Env
  | 0 => s | 1 => z | 2 => base | 3 => width | _ => W
include P in
theorem tailExact3412(k s z base width W:A.α):
    feval E (Arithmetic.push k (tailEnv3412 A s z base width W)) tailEqD3412↔
      (leP A k s→∀off,ltP A off width→
        ((M).bit (rowAddr2965 A base width z off) W↔(M).bit (rowAddr2965 A base width (A.add z k) off) W)):=by
  unfold tailEqD3412
  change (feval E _ (dle _ _)→∀off,feval E (Arithmetic.push off (Arithmetic.push k (tailEnv3412 A s z base width W))) (dlt _ _)→feval E _ (iffD3394 _ _))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  apply forall_congr';intro off
  rw [Arithmetic.dlt_eval E H,iffDExact3394 A P,bitD_internal E H Q,bitD_internal E H Q]
  rfl

include P in
theorem searchFreezeAt3412(q b n T e W F i terminal:A.α)
    (h:SearchPrefix3399 A P q b n T T e W F)(hi:ltP A i T)
    (ht:leP A q terminal)(hb:leP A terminal (sc M q))
    (hflag:(M).bit (sStateAt M q b n T i terminal) W):
    ∀off,ltP A off (sRowSize M q n T)→
      ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) i off) W↔
       (M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) (A.succ i) off) W):=by
  obtain ⟨s,hs,hot,_ ,freeze⟩:=h.step i hi
  obtain ⟨v,hv,onehot⟩:=(h.shape i (lt_le A _ _ hi)).1
  have he:s=terminal:=((onehot s hs).mp hot).trans ((onehot terminal hb).mp hflag).symm
  subst s
  intro off hoff
  have hsame:=freeze ht off (lt_le A _ _ hoff) ((strictPA3085 A P _ _).mpr hoff)
  rw [scEq3005 A P] at hsame
  exact hsame

-- The *entire* frozen row stays bit-identical through an arbitrary internal
-- duration in the same trace. Includes actual output, not just terminal flag.
include P in
theorem searchFrozenTail3412(q b n T e W F z s terminal:A.α)
    (h:SearchPrefix3399 A P q b n T T e W F)
    (hEnd:leP A (A.add z s) T)
    (ht:leP A q terminal)(hb:leP A terminal (sc M q))
    (hflag:(M).bit (sStateAt M q b n T z terminal) W):
    ∀off,ltP A off (sRowSize M q n T)→
      ((M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) z off) W↔
       (M).bit (rowAddr2965 A (rankSize2965 A P q b) (sRowSize M q n T) (A.add z s) off) W):=by
  let base:=rankSize2965 A P q b
  let width:=sRowSize M q n T
  let ρ:=tailEnv3412 A s z base width W
  have hBase:feval E (Arithmetic.push A.zero ρ) tailEqD3412:=
    (tailExact3412 A P _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0];intro off _;rfl)
  have step(k:A.α)(prev:feval E (Arithmetic.push k ρ) tailEqD3412):
      feval E (Arithmetic.push (A.succ k) ρ) tailEqD3412:=by
    apply (tailExact3412 A P _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add z k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ z hlt) hEnd
    have old:∀off,ltP A off width→((M).bit (rowAddr2965 A base width z off) W↔(M).bit (rowAddr2965 A base width (A.add z k) off) W):=
      (tailExact3412 A P _ _ _ _ _ _).mp prev (lt_le A _ _ hlt)
    have newFlag:(M).bit (sStateAt M q b n T (A.add z k) terminal) W:=
      (old terminal (searchStateBound3404 A P q n T terminal hb)).mp hflag
    have next:=searchFreezeAt3412 A P q b n T e W F (A.add z k) terminal h hi ht hb newFlag
    intro off hoff
    rw [(C).addS]
    exact (old off hoff).trans (next off hoff)
  exact (tailExact3412 A P _ _ _ _ _ _).mp (expanded_induction A C tailEqD3412 ρ hBase step s) (le_refl A C _)
#print axioms tailExact3412
#print axioms searchFreezeAt3412
#print axioms searchFrozenTail3412
end ATG.PAResearch.D3412
