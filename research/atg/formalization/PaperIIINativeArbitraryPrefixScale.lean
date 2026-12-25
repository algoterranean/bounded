import PaperIIINativeZeroHostScale
import PaperIIINativeHostStepTransfer

namespace ATGPaperIIINativeArbitraryPrefixScale
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativePackedLocal ATGPaperIIINativeIteration ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open ATGPaperIIINativeZeroHostScale
open PaperI.Native ATGPaperIIINativeRailBound
open ATGPaperIIINativeSelector ATGPaperIIINativePlan ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact
open ATGPaperIIINativeInvariant ATGPaperIIINativePackedProject ATGPaperIIICNClosedGuard
set_option linter.unusedSimpArgs false

/-- An actual marked arbitrary input prefix, not restricted to tautology
    blocks. The marker at raw cutoff k is newly written; every earlier
    genuine raw bit is copied exactly, including nonstandard positions. -/
theorem marked_prefix_create (M : Model) (HV : Satisfies M V0.Axiom) (F : M.Str) (k : M.Num) :
    ∃ P,M.length P=suc M k ∧ M.bit k P ∧ ∀ j,strict M j k→(M.bit j P↔M.bit j F) := by
  let s : SEnv M:=fun _=>F
  let BF:=basic_facts M HV s
  let p : Formula := .or (.eq (.var 0) (.var 1)) (.bit (.var 0) 0)
  obtain ⟨P,hL,H⟩:=comprehension_of_satisfies M HV p (fun _=>k) s (suc M k)
  have he := H k ⟨le_suc BF _ _ (le_refl BF _),neq_suc_self BF _⟩
  have hM : M.bit k P := he.mpr (Or.inl rfl)
  refine ⟨P,BF.B7 _ _ hL (suc_le_of_strict BF _ _ (BF.L1 _ _ hM)),hM,?_⟩
  intro j hj
  have HE := H j (strict_le_trans BF HV s _ _ _ hj (le_suc BF _ _ (le_refl BF _)))
  change M.bit j P ↔ j=k∨M.bit j F at HE
  simp [hj.2] at HE
  exact HE

/-- For any separately fixed legal target code, actual MCVP evaluation
    needed to generate its chronological history at time T on an input of
    raw length n≤T fits the *same* supplied B guard at T. T=0 uses the
    fixed admitted unit guard. -/
theorem B_nativeEvalAt_time_guard (M : Model) (HV : Satisfies M V0.Axiom)
    (p a : Nat) (hp : 0<p)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (C : Code) (n T x hT hx : M.Num) (ss : SEnv M)
    (H : Eval M (guardEnv T x hT hx) ss (pureGuard cnExp p a))
    (hn : M.le n T) : NativeEvalAt M C n T := by
  let BF:=basic_facts M HV ss
  let K:=max 4 C.q
  have hK : 0<K := by dsimp [K];omega
  by_cases h0 : T=M.zero
  · subst T
    let one:=nv M 1
    have hpos : strict M M.zero one := nv_strict BF 0 1 (by decide)
    obtain ⟨hQ,_,_⟩:=fixedCode_small_power M HV ss one C hpos
    have hN : n=M.zero:=BF.B7 _ _ hn (BF.B9 _)
    subst n
    exact B_nativeEvalAt_bounded M HV p a K hp hK hB C M.zero M.zero one one one one ss
      (unit_guard M HV ss p a) hpos hQ (BF.B9 _) (BF.B9 _)
  · have hpos : strict M M.zero T := ⟨BF.B9 _,Ne.symm h0⟩
    obtain ⟨hQ,_,hTime⟩:=fixedCode_small_power M HV ss T C hpos
    have h24 : M.le T (shortRaw M T) := by
      have h := mul_mono BF HV ss (nv M 1) (nv M 24) T (nv_le BF _ _ (by decide))
      rw [nv_one BF HV ss,one_mul BF HV ss] at h
      exact h
    have hTB : M.le T (powM M (M.add (suc M T) (suc M T)) K) :=
      le_trans BF HV ss _ _ _ (le_suc BF _ _ h24) hTime
    exact B_nativeEvalAt_bounded M HV p a K hp hK hB C n T T x hT hx ss H hpos hQ
      (le_trans BF HV ss _ _ _ hn hTB) hTB

/-- Bundled genuine short chronological history on raw length T through
    time T, copying the original arbitrary input word through cutoff T. -/
structure PrefixTimeHistory (M : Model) (C : Code) (T : M.Num) (F Fs W : M.Str) : Prop where
  shortLen : M.length Fs=suc M T
  shortMark : M.bit T Fs
  agreement : ∀ j,strict M j T→(M.bit j Fs↔M.bit j F)
  length : M.length W=suc M (totalM M C.q T T)
  marker : M.bit (totalM M C.q T T) W
  rank : RankBits M W C.q
  shape : ∀ i,M.le i T→ LocalShape M (nv M C.q) T T i
    (RowRead M (nv M C.q) (nv M (width C.q)) T T W i)
  init : ∀ f,Well M (nv M C.q) T T f→
    (RowRead M (nv M C.q) (nv M (width C.q)) T T W M.zero (addr M (nv M C.q) T T f) ↔
      nativeInitTruth M (nv M C.q) T T (addr M (nv M C.q) T T f))
  step : ∀ i,strict M i T→∃ S P,
    Selected M (nv M C.q) T T i Fs (RowRead M (nv M C.q) (nv M (width C.q)) T T W i) S ∧
    PlanFor M C T S P ∧ PlanBounds M C T i P ∧
    ∀ f,Well M (nv M C.q) T T f→
      (RowRead M (nv M C.q) (nv M (width C.q)) T T W (suc M i) (addr M (nv M C.q) T T f) ↔
        FieldTruth M (nv M C.q) T T S P (RowRead M (nv M C.q) (nv M (width C.q)) T T W i) f)
  headBound : ∀ i,M.le i T→∀ h,M.le h (suc M T)→
    RowRead M (nv M C.q) (nv M (width C.q)) T T W i (inCol M (nv M C.q) h)→M.le h i

theorem prefix_time_history (M : Model) (HV : Satisfies M V0.Axiom)
    (p a : Nat) (hp : 0<p)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (C : Code) (E0 : Bits) (hpC : parseMarked .search E0=some C)
    (T x hT hx : M.Num) (F : M.Str) (ss : SEnv M)
    (H : Eval M (guardEnv T x hT hx) ss (pureGuard cnExp p a)) :
    ∃ Fs W,PrefixTimeHistory M C T F Fs W := by
  let BF:=basic_facts M HV ss
  obtain ⟨Fs,hFL,hFM,hAgree⟩:=marked_prefix_create M HV F T
  have hEval := B_nativeEvalAt_time_guard M HV p a hp hB C T T x hT hx ss H (le_refl BF _)
  obtain ⟨W,hL,hM,hR,hShape,hInit,hStep⟩:=native_packed_local_at M HV C E0 hpC T T Fs hEval
  exact ⟨Fs,W,hFL,hFM,hAgree,hL,hM,hR,hShape,hInit,hStep,
    packed_head_time_bound M HV C T T Fs W hInit hStep⟩

/-- Exact guard rebasing from the existing fixedPrefixGrant's five-number
    assignment T,x,hT,hx,raw-length, with no change to the original guard. -/
theorem prefix_guard_rebase (M : Model) (n : NEnv M) (s : SEnv M) (p a : Nat)
    (H : Eval M n s (pureGuard cnExp p a)) :
    Eval M (guardEnv (n 0) (n 1) (n 2) (n 3)) s (pureGuard cnExp p a) :=
  (pureGuard_rebase M n s p a).mp H

end ATGPaperIIINativeArbitraryPrefixScale
#print axioms ATGPaperIIINativeArbitraryPrefixScale.marked_prefix_create
#print axioms ATGPaperIIINativeArbitraryPrefixScale.B_nativeEvalAt_time_guard
#print axioms ATGPaperIIINativeArbitraryPrefixScale.prefix_time_history
#print axioms ATGPaperIIINativeArbitraryPrefixScale.prefix_guard_rebase
