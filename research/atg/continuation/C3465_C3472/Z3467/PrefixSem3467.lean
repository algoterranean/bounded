import GreedyChoice3459
import OutputPrefixSyntax3463
namespace ATG.PAResearch.Z3467
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3339 ATG.PAResearch.Z3379 ATG.PAResearch.Z3459
open ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open Arithmetic (feval teval)
set_option maxHeartbeats 11000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Prefix agreement is with the real output payload fields of the
-- historical W_e history, not a freely supplied candidate prefix.
def OutAgree3467(q b n T row W out a:A.α):Prop:=
  ∀j,ltP A j out→((M).bit j a↔(M).bit (sOutBit M q b n T row j) W)
def OutPrefixSem3467(q b n T row W out U F:A.α):Prop:=
  ∀a,Check A P rawCheckD (rawEnv A U a)↔Check A P rawCheckD (rawEnv A F a)∧
    OutAgree3467 A P q b n T row W out a

-- Actual literal PA syntax, with all free numerical terms lifted when
-- entering the witness and bounded payload quantifiers.
def outAgreeD3467(q b n T row W out a:PATerm):DFormula:=
  dallBelow out (bothImp3463 (bitD (liftT a) (.var 0))
    (bitD (liftT W) (outBitT3463 (liftT q) (liftT b) (liftT n) (liftT T) (liftT row) (.var 0))))

include P in
theorem outAgreeDExact3467(ρ:A.Env)(q b n T row W out a:PATerm):
    feval E ρ (outAgreeD3467 q b n T row W out a)↔
    OutAgree3467 A P (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row)
      (teval E ρ W) (teval E ρ out) (teval E ρ a):=by
  unfold outAgreeD3467 OutAgree3467
  rw [Arithmetic.dallBelow_eval E H]
  apply forall_congr';intro j
  apply imp_congr_right;intro _
  rw [bothImpExact3463 A P,bitD_internal E H Q,bitD_internal E H Q,outBitTExact3463 A P]
  simp only [Arithmetic.liftT_eval,Arithmetic.teval]
  rfl

def outPrefixSemD3467(q b n T row W out U F:PATerm):DFormula:=
  .all (bothImp3463 (checkD3339 (liftT U) (.var 0))
    (dand (checkD3339 (liftT F) (.var 0))
      (outAgreeD3467 (liftT q) (liftT b) (liftT n) (liftT T) (liftT row) (liftT W) (liftT out) (.var 0))))

include P in
theorem outPrefixSemDExact3467(ρ:A.Env)(q b n T row W out U F:PATerm):
    feval E ρ (outPrefixSemD3467 q b n T row W out U F)↔
    OutPrefixSem3467 A P (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row)
      (teval E ρ W) (teval E ρ out) (teval E ρ U) (teval E ρ F):=by
  unfold outPrefixSemD3467 OutPrefixSem3467
  change (∀a,feval E (Arithmetic.push a ρ) (bothImp3463 _ _))↔_
  apply forall_congr';intro a
  rw [bothImpExact3463 A P,Arithmetic.dand_eval,checkD_exact3339 A P,checkD_exact3339 A P,outAgreeDExact3467 A P]
  simp only [Arithmetic.liftT_eval,Arithmetic.teval]
  rfl

theorem prefixSemBase3467(q b n T row W F:A.α):
    OutPrefixSem3467 A P q b n T row W A.zero F F:=by
  intro a
  exact ⟨fun h=>⟨h,fun j hj=>False.elim (not_lt_zero A C _ hj)⟩,And.left⟩

include P in
theorem outAgreeExtend3467(q b n T row row' W out a:A.α)
    (hkeep:∀j,ltP A j out→((M).bit (sOutBit M q b n T row j) W↔(M).bit (sOutBit M q b n T row' j) W)):
    OutAgree3467 A P q b n T row' W (A.succ out) a↔
      OutAgree3467 A P q b n T row W out a∧
      ((M).bit out a↔(M).bit (sOutBit M q b n T row' out) W):=by
  constructor
  · intro h
    exact ⟨fun j hj=>(h j (lt_trans A C _ _ _ hj (lt_self_succ A C _))).trans (hkeep j hj).symm,
      h out (lt_self_succ A C _)⟩
  · rintro ⟨h,hout⟩ j hj
    rcases (lt_succ_cases A C j out).mp hj with hlt|rfl
    · exact (h j hlt).trans (hkeep j hlt)
    · exact hout

-- After actual retention of old bits and the emission of one chosen
-- bit, the exact child query encodes the updated physical prefix.
include P in
theorem prefixSemExtend3467(q b n T row row' W out U U' F pol:A.α)
    (h:OutPrefixSem3467 A P q b n T row W out U F)
    (hchild:∀a,Check A P rawCheckD (rawEnv A U' a)↔
      Check A P rawCheckD (rawEnv A U a)∧((M).bit out a↔pol=oneA A))
    (hkeep:∀j,ltP A j out→((M).bit (sOutBit M q b n T row j) W↔(M).bit (sOutBit M q b n T row' j) W))
    (hemits:(M).bit (sOutBit M q b n T row' out) W↔pol=oneA A):
    OutPrefixSem3467 A P q b n T row' W (A.succ out) U' F:=by
  intro a
  rw [hchild a,h a,outAgreeExtend3467 A P _ _ _ _ _ _ _ _ _ hkeep]
  constructor
  · rintro ⟨⟨hf,ha⟩,hb⟩
    exact ⟨hf,ha,hb.trans hemits.symm⟩
  · rintro ⟨hf,ha,hb⟩
    exact ⟨⟨hf,ha⟩,hb.trans hemits⟩

-- Exact prefix in the read-back marked output itself. This lets the
-- existing full-payload historical Val theorem apply at final width.
include P in
theorem prefixSemReadback3467(q b n T row W out U F p:A.α)
    (h:OutPrefixSem3467 A P q b n T row W out U F)
    (hbits:∀j,ltP A j out→((M).bit j p↔(M).bit (sOutBit M q b n T row j) W)):
    PrefixVal3339 A P U F p out:=by
  intro a
  rw [h a]
  apply and_congr Iff.rfl
  constructor
  · intro ha j hj;exact (ha j hj).trans (hbits j hj).symm
  · intro ha j hj;exact (ha j hj).trans (hbits j hj)

#print axioms outAgreeDExact3467
#print axioms outPrefixSemDExact3467
#print axioms prefixSemBase3467
#print axioms outAgreeExtend3467
#print axioms prefixSemExtend3467
#print axioms prefixSemReadback3467
end ATG.PAResearch.Z3467
