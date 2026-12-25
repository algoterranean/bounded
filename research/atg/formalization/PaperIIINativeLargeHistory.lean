import PaperIIINativeLargeShape
import PaperIIINativeHostStepTransfer
import PaperIIINativeEvalValid
import PaperIIINativeBoundedHead

namespace ATGPaperIIINativeLargeHostProjection
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIINativeSelector ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATGPaperIIINativeIteration ATGPaperIIINativePlan ATGPaperIIINativeFieldExact
open ATGPaperIIINativePackedProject ATGPaperIIINativePackedLocal ATGPaperIIINativeDynamicChecker ATGPaperIIINativeStaticChecker
open ATGPaperIIINativeHostStepTransfer ATGPaperIIINativeRailBound ATGPaperIIINativeShape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000

/-- The actual packed physical witness and its literal-row semantics. -/
structure NativePackedRows (M : Model) (C : Code) (n T : M.Num) (F W : M.Str) : Prop where
  length : M.length W=suc M (totalM M C.q n T)
  marker : M.bit (totalM M C.q n T) W
  rank : RankBits M W C.q
  shape : ∀ i,M.le i T→LocalShape M (nv M C.q) n T i (RowRead M (nv M C.q) (nv M (width C.q)) n T W i)
  init : ∀ f,Well M (nv M C.q) n T f→
    (RowRead M (nv M C.q) (nv M (width C.q)) n T W M.zero (addr M (nv M C.q) n T f) ↔
      nativeInitTruth M (nv M C.q) n T (addr M (nv M C.q) n T f))
  step : ∀ i,strict M i T→∃ S P,Selected M (nv M C.q) n T i F
      (RowRead M (nv M C.q) (nv M (width C.q)) n T W i) S ∧
      PlanFor M C n S P ∧ PlanBounds M C n i P ∧
      ∀ f,Well M (nv M C.q) n T f→
        (RowRead M (nv M C.q) (nv M (width C.q)) n T W (suc M i) (addr M (nv M C.q) n T f) ↔
          FieldTruth M (nv M C.q) n T S P (RowRead M (nv M C.q) (nv M (width C.q)) n T W i) f)

theorem native_rows_of_eval (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C) (n T : M.Num) (F : M.Str)
    (hEval : NativeEvalAt M C n T) : ∃ Ws,NativePackedRows M C n T F Ws := by
  obtain ⟨W,hL,hM,hR,hS,hI,hStep⟩:=native_packed_local_at M HV C E0 hp n T F hEval
  exact ⟨W,hL,hM,hR,hS,hI,hStep⟩

/-- Same genuine history on full layout, with arbitrary full-host length.
    The old input was only required to agree below its actual wall. -/
theorem native_rows_extend (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (ns nl T : M.Num) (Fs Fl Ws : M.Str)
    (hn : M.le ns nl) (hT : M.le T (suc M ns))
    (hInput : ∀ j,strict M j ns→(M.bit j Fs ↔ M.bit j Fl))
    (H : NativePackedRows M C ns T Fs Ws) : ∃ Wl,NativePackedRows M C nl T Fl Wl := by
  let s : SEnv M:=fun _=>Ws
  let BF:=basic_facts M HV s
  let q:=nv M C.q
  let b:=nv M (width C.q)
  obtain ⟨Wl,Pj⟩:=large_projection_create BF HV s M HV C.q ns nl T Ws hn
  refine ⟨Wl,Pj.length,Pj.marker,Pj.rank,?_,?_,?_⟩
  · exact fun i hi=>large_shape M HV C.q ns nl T i Ws Wl hn hi Pj (H.shape i hi)
  · exact large_init M HV C.q ns nl T Ws Wl hn Pj H.init
  · intro i hi
    obtain ⟨S,P,hS,hP,hB,hStep⟩:=H.step i hi
    have hHead : M.le S.h i := packed_head_time_bound M HV C ns T Fs Ws H.init H.step i hi.1 S.h hS.2.2.1 hS.2.2.2.1
    have hNext:=suc_le_of_strict BF _ _ hi
    obtain ⟨hS',hP',hB',hStep'⟩:=native_step_host_transfer M HV s C ns nl T i Fs Fl S P
      (RowRead M q b ns T Ws i) (RowRead M q b nl T Wl i)
      (RowRead M q b ns T Ws (suc M i)) (RowRead M q b nl T Wl (suc M i))
      hn hi hT hHead hInput (Pj.common i hi.1) (Pj.common _ hNext) (Pj.extra _ hNext) hS hP hB hStep
    exact ⟨S,P,hS',hP',hB',hStep'⟩

/-- Complete literal original checker from the real chronological physical
    row witness (no TV0 or circuit oracle premise). -/
theorem native_rows_dynamic (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E F W : M.Str) (hE : FixedBits M E E0) (n T : M.Num)
    (hFlen : M.length F=suc M n) (hFmark : M.bit n F)
    (H : NativePackedRows M C n T F W) :
    Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (dynamicBodyFormula .search) := by
  let q:=nv M C.q
  let b:=nv M (width C.q)
  let BF:=basic_facts M HV (fun _=>F)
  let s:=strings E W F
  simp only [dynamicBodyFormula,PaperI.NativeFormula.and,eq,bit,len,add,mul,succ,one,numeral,free,
    all,imp,lt,le,Eval,evalTerm,push,env,strings,evalNatTerm_generic,dynRankSize,dynRowSize,dynOutBase,
    dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,tapes,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
    show (3:Nat)≠2 by decide,show (2:Nat)*2=4 by decide,ATGPaperIIINativeCheckerLive.numValue_nv,nv_add BF,nv_mul BF]
  refine ⟨hFlen,hFmark,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.reduceAdd,Nat.reduceEqDiff,if_false,ATGPaperIIINativeCheckerLive.numValue_nv,nv_add BF,nv_mul BF,totalM,rowSizeM,headBaseM,suc] using H.length
  · simpa only [Nat.reduceAdd,Nat.reduceEqDiff,if_false,ATGPaperIIINativeCheckerLive.numValue_nv,nv_add BF,nv_mul BF,totalM,rowSizeM,headBaseM,suc] using H.marker
  · exact init_accept M HV q b n T E W F H.init
  · intro i hi
    rw [← shape_bind_formula,row_substitute]
    exact (literalShape_sem M HV q b n T i E W F).mpr (H.shape i hi)
  · intro i _ hi
    rw [← step_bind_formula,row_substitute]
    obtain ⟨S,P,hS,hP,hB,hStep⟩ := H.step i hi
    exact step_accept M HV C E0 hp E W F hE H.rank n T i hi S P (H.shape i hi.1) hS hP hB hStep

theorem native_rows_valid (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E F W : M.Str) (hE : FixedBits M E E0) (hLen : M.length E=nv M E0.length)
    (n T : M.Num) (hFlen : M.length F=suc M n) (hFmark : M.bit n F)
    (H : NativePackedRows M C n T F W) :
    Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (validNativeTraceFormula .search) := by
  let BF:=basic_facts M HV (fun _=>F)
  have hL : M.le (nv M ((C.q+2)*width C.q)) (M.length W) := by
    rw [H.length];exact le_suc BF _ _ (BF.B8 _ _)
  exact ⟨static_accept M HV C E0 hp E W F hE hLen H.rank hL n T,
    native_rows_dynamic M HV C E0 hp E F W hE n T hFlen hFmark H⟩

#print axioms native_rows_of_eval
#print axioms native_rows_extend
#print axioms native_rows_dynamic
#print axioms native_rows_valid
end ATGPaperIIINativeLargeHostProjection
