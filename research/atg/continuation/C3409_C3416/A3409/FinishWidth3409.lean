import EndEnter3409
import EndScan3409
import EndMarker3409
namespace ATG.PAResearch.A3409
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Exact full end-of-scan suffix for arbitrary internal unary maximum:
-- right marker observation, sweep from current run+1 to max+1, append
-- the right marker2 and enter the actual inputback state10.
include P in
theorem finishWidth(ρ:A.Env)(q b n T i e W F run mx d:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hgap:A.add run d=mx)
    (hEnd:ltP A (A.add (sc M i) d) T)
    (hf:WidthFrame A P q b n T i (num M 1) (sc M n) (A.succ run) mx W):
    MarkedWidthFrame A P q b n T (sc M (A.add (sc M i) d)) (sc M n) mx W:=by
  have hi:ltP A i T:=lt_trans A C _ _ _ (lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (add_ge_left A _ _)) hEnd
  have h9:=canonicalEndEnter A P ρ q b n T i e W F (A.succ run) mx ctx hi hf
  have hgap':A.add (A.succ run) d=A.succ mx:=by rw [succ_add A C,hgap]
  have hblank:=endBlank A P ρ d (A.succ run) q b n T (sc M i) e W F (sc M n) mx ctx (le_refl A C _)
    (succ_pos A C _) hgap' (lt_le A _ _ hEnd) h9
  exact endMarkerStep A P ρ q b n T (A.add (sc M i) d) e W F (sc M n) mx ctx hEnd (le_refl A C _) hblank

-- Exact blank entry frame now has zero unary run and max. The head
-- location 1 is the next unary slot, not a paid run length.
include P in
theorem widthInitial(ρ:A.Env)(q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hWrap:q=wrapQ A P (ρ 2))(ht:ltP A A.zero T):
    WidthFrame A P q b n T (sc M A.zero) (num M 1) (A.succ A.zero) (A.succ A.zero) A.zero W:=by
  have hh:=actualPackedWidthEntry A P ρ q b n T e W F ctx.hQ ctx.hb ctx.hWidth hWrap ctx.hBits ctx.hBody ctx.hR ht
  have hH:initH A P=scanH A (A.succ A.zero):=by
    funext j;unfold initH scanH;split_ifs <;> rfl
  have hV:initV A P=scanV A P A.zero:=by
    funext j p
    unfold initV scanV widthCell
    by_cases hj:j=A.zero <;> by_cases hp:p=A.zero <;> simp [hj,hp]
    have hn:¬leP A p A.zero:=by intro h;exact hp (le_antisymm A C _ _ h (zero_le A C _))
    simp [hn]
  rw [hH,hV,show (M).one=num M 1 from (zero_add A C _).symm] at hh
  change WidthFrame A P q b n T (sc M A.zero) (num M 1) (num M 1) (A.succ A.zero) A.zero W at hh
  have he:num M 1=A.succ A.zero:=by rw [numSucc2973 A P 0];rfl
  exact he ▸ hh

#print axioms finishWidth
#print axioms widthInitial
end ATG.PAResearch.A3409
