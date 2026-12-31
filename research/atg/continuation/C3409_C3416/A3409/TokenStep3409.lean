import Canonical3409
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

include P in
theorem widthCellNat(h mx:A.α):∃v:Nat,v<3∧widthCell A P mx h=num M v:=by
  unfold widthCell
  split_ifs
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨0,by decide,rfl⟩

include P in
theorem canonicalPrefix(ρ:A.Env)(q b n T i e W F ip h mx:A.α)(s a:Nat)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:ltP A ip (sc M n))
    (hs:0<s)(hs':s<4)(ha:1≤a)(ha':a≤2)(hsym:inputSymbolI M n ip (num M a) F)
    (hf:WidthFrame A P q b n T i (num M s) ip h mx W):
    WidthFrame A P q b n T (sc M i) (num M (2*s+(a-1))) (sc M ip) h mx W:=by
  obtain ⟨v,hv,he⟩:=widthCellNat A P h mx
  exact widthPrefixStep A P ρ q b n T i e W F ip A.zero s a 0 v (scanH A h) (scanV A P mx)
    ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht hs hs' ha ha' (by decide) hv hf.1 hip hsym
    (scanWorkZero A P _ _) ((scanWorkOne A P _ _).trans he) (zero_le A C _) hf.2

include P in
theorem canonicalThirdOther(ρ:A.Env)(q b n T i e W F ip run mx:A.α)(s a:Nat)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:ltP A ip (sc M n))
    (hs:4≤s)(hs':s<8)(ha:1≤a)(ha':a≤2)(hNot:2*(s-4)+(a-1)≠4)
    (hsym:inputSymbolI M n ip (num M a) F)
    (hf:WidthFrame A P q b n T i (num M s) ip (A.succ run) mx W):
    WidthFrame A P q b n T (sc M i) (num M 8) (sc M ip) run mx W:=by
  obtain ⟨v,hv,he⟩:=widthCellNat A P (A.succ run) mx
  apply canonicalEcho A P ρ q b n T i e W F ip (sc M ip) (A.succ run) run mx s a v 8 2 0 ctx ht
    (by omega) (by omega) hv (by decide) (thirdOtherTable s a 0 v hs hs' ha ha' (by decide) hv hNot) hf (lt_le A _ _ hip) hsym he
  · exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr hip,rfl⟩⟩)
  · exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩

include P in
theorem strokeHCanon(run:A.α):strokeH A P (scanH A (A.succ run))=scanH A (A.succ (A.succ run)):=by
  funext j;unfold strokeH scanH; by_cases h:j=A.zero <;> simp [h,scEq3005 A P]

include P in
theorem strokeVCanon(run mx:A.α)(hr:leP A run mx):
    strokeV A P (scanH A (A.succ run)) (scanV A P mx)=scanV A P (maxStep A run mx):=by
  funext j p
  unfold strokeV scanH scanV
  by_cases hz:j=A.zero
  · simp [hz]
  · simp [hz]
    exact widthCellGrow A P run mx p hr

include P in
theorem canonicalThirdStroke(ρ:A.Env)(q b n T i e W F ip run mx:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:ltP A ip (sc M n))
    (hr:leP A run mx)(hsym:inputSymbolI M n ip (num M 1) F)
    (hf:WidthFrame A P q b n T i (num M 6) ip (A.succ run) mx W):
    WidthFrame A P q b n T (sc M i) (num M 1) (sc M ip) (A.succ (A.succ run)) (maxStep A run mx) W:=by
  obtain ⟨v,hv,he⟩:=widthCellNat A P (A.succ run) mx
  have hh:=widthStrokeStep A P ρ q b n T i e W F ip A.zero 0 v (scanH A (A.succ run)) (scanV A P mx)
    ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht (by decide) hv hf.1 hip hsym
    (scanWorkZero A P _ _) ((scanWorkOne A P _ _).trans he) (zero_le A C _) hf.2
  rw [strokeHCanon A P,strokeVCanon A P run mx hr] at hh
  exact hh

#print axioms widthCellNat
#print axioms canonicalPrefix
#print axioms canonicalThirdOther
#print axioms strokeHCanon
#print axioms strokeVCanon
#print axioms canonicalThirdStroke
end ATG.PAResearch.A3409
