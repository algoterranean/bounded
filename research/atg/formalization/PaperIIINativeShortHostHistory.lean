import PaperIIINativeScaleBounds
import PaperIIINativeBoundedHead

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIICNBareTotal ATGPaperIIICNBareLaws
open ATGPaperIIIGenericScanGrant ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIINativeSelector ATGPaperIIINativePhysicalLayout ATGPaperIIINativePlan ATGPaperIIINativeFieldExact
open ATGPaperIIINativePackedProject ATGPaperIIINativePackedLocal ATGPaperIIINativeIteration
open ATGPaperIIIInterpreterGrant ATGPaperIIINativeRailBound
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

def shortRaw (M : Model) (r : M.Num) := M.mul (nv M 24) r
def shortTime (M : Model) (r : M.Num) := suc M (shortRaw M r)

theorem fixedCode_small_power (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (r : M.Num) (C : Code)
    (hr : strict M M.zero r) :
    let K:=max 4 C.q
    M.le (nv M C.q) (powM M (M.add (suc M r) (suc M r)) K) ∧
    M.le (shortRaw M r) (powM M (M.add (suc M r) (suc M r)) K) ∧
    M.le (shortTime M r) (powM M (M.add (suc M r) (suc M r)) K) := by
  let BF:=basic_facts M HV s
  let A:=M.add (suc M r) (suc M r)
  let K:=max 4 C.q
  have hOne : M.le M.one (suc M r) := by
    rw [←nv_one BF HV s];exact suc_le_suc BF _ _ (BF.B9 _)
  have hTwo : M.le (nv M 2) A := by
    have he:=le_trans BF HV s _ _ _ (add_le_add_right BF HV s _ _ M.one hOne)
      (add_le_add_left BF HV s _ _ (suc M r) hOne)
    rw [←nv_one BF HV s,nv_add BF] at he
    exact he
  have hA1:M.le M.one A:=le_trans BF HV s _ _ _ (by rw [←nv_one BF HV s];exact nv_le BF 1 2 (by decide)) hTwo
  have hq:M.le (nv M C.q) (powM M A K) := by
    have hq' := pow_mono BF HV s (nv M 2) A C.q hTwo
    rw [powM_nv BF HV s] at hq'
    exact le_trans BF HV s _ _ _ (nv_le BF _ _ (Nat.le_of_lt (Nat.lt_two_pow_self))) (le_trans BF HV s _ _ _ hq'
      (pow_exponent_mono BF HV s A _ _ hA1 (Nat.le_max_right _ _)))
  have ht : M.le (shortTime M r) (powM M A 4) := scan_time_poly M HV s r hr
  have ht':M.le (shortTime M r) (powM M A K):=
    le_trans BF HV s _ _ _ ht (pow_exponent_mono BF HV s A _ _ hA1 (Nat.le_max_left _ _))
  exact ⟨hq,le_trans BF HV s _ _ _ (le_suc BF _ _ (le_refl BF _)) ht',ht'⟩

/-- Exact original chronological physical history on the active r-block host,
    with genuine input flags and all state/work/output fields. -/
structure ShortHostHistory (M : Model) (C : Code) (r : M.Num) (X F W : M.Str) : Prop where
  host : HostSem M r F X
  length : M.length W=suc M (totalM M C.q (shortRaw M r) (shortTime M r))
  marker : M.bit (totalM M C.q (shortRaw M r) (shortTime M r)) W
  rank : RankBits M W C.q
  shape : ∀ i,M.le i (shortTime M r)→ LocalShape M (nv M C.q) (shortRaw M r) (shortTime M r) i
    (RowRead M (nv M C.q) (nv M (width C.q)) (shortRaw M r) (shortTime M r) W i)
  init : ∀ f,Well M (nv M C.q) (shortRaw M r) (shortTime M r) f→
    (RowRead M (nv M C.q) (nv M (width C.q)) (shortRaw M r) (shortTime M r) W M.zero
      (addr M (nv M C.q) (shortRaw M r) (shortTime M r) f) ↔
        nativeInitTruth M (nv M C.q) (shortRaw M r) (shortTime M r)
          (addr M (nv M C.q) (shortRaw M r) (shortTime M r) f))
  step : ∀ i,strict M i (shortTime M r)→∃ S P,
    ATGPaperIIINativeSelector.Selected M (nv M C.q) (shortRaw M r) (shortTime M r) i F
      (RowRead M (nv M C.q) (nv M (width C.q)) (shortRaw M r) (shortTime M r) W i) S ∧
    PlanFor M C (shortRaw M r) S P ∧ PlanBounds M C (shortRaw M r) i P ∧
    ∀ f,Well M (nv M C.q) (shortRaw M r) (shortTime M r) f→
      (RowRead M (nv M C.q) (nv M (width C.q)) (shortRaw M r) (shortTime M r) W (suc M i)
        (addr M (nv M C.q) (shortRaw M r) (shortTime M r) f) ↔
        FieldTruth M (nv M C.q) (shortRaw M r) (shortTime M r) S P
          (RowRead M (nv M C.q) (nv M (width C.q)) (shortRaw M r) (shortTime M r) W i) f)
  headBound : ∀ i,M.le i (shortTime M r)→∀ h,M.le h (suc M (shortRaw M r))→
    RowRead M (nv M C.q) (nv M (width C.q)) (shortRaw M r) (shortTime M r) W i (inCol M (nv M C.q) h)→M.le h i

theorem B_short_host_history (M : Model) (HV : Satisfies M V0.Axiom) (p a : Nat) (hp:0<p)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (C : Code) (E0 : Bits) (hC : parseMarked .search E0=some C)
    (r x hr hx : M.Num) (X : M.Str)
    (hguard : Eval M (guardEnv r x hr hx) (fun _=>X) (pureGuard cnExp p a)) (hrpos : strict M M.zero r) :
    ∃ F W,ShortHostHistory M C r X F W := by
  let K:=max 4 C.q
  let s : SEnv M:=fun _=>X
  obtain ⟨hq,hn,hT⟩:=fixedCode_small_power M HV s r C hrpos
  obtain ⟨F,hF⟩:=host_full_create M HV r X
  have hEval:=B_nativeEvalAt_bounded M HV p a K hp (by dsimp [K];omega) hB C (shortRaw M r) (shortTime M r)
    r x hr hx s hguard hrpos hq hn hT
  obtain ⟨W,hL,hM,hR,hS,hI,hStep⟩:=native_packed_local_at M HV C E0 hC _ _ F hEval
  exact ⟨F,W,hF,hL,hM,hR,hS,hI,hStep,packed_head_time_bound M HV C _ _ F W hI hStep⟩

#print axioms fixedCode_small_power
#print axioms B_short_host_history
end ATGPaperIIIInterpreterSchedule
