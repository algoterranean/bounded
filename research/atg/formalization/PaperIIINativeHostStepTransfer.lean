import PaperIIIInterpreterShortHost
import PaperIIINativePackedLocal

namespace ATGPaperIIINativeHostStepTransfer
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector
open ATGPaperIIINativePlan ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact
open ATGPaperIIIInterpreterShortHost
set_option linter.unusedSimpArgs false

/-- The exact typed common-coordinate transfer between short and large
    physical row layouts, with no assumption on unused large input flags. -/
def CommonFields (M : Model) (q ns nl T : M.Num) (Ps Pl : M.Num→Prop) : Prop :=
  ∀ f,Well M q ns T f→(Pl (addr M q nl T f) ↔ Ps (addr M q ns T f))

/-- All new input-head coordinates beyond short right sentinel are false. -/
def ExtraInputZero (M : Model) (q ns nl : M.Num) (Pl : M.Num→Prop) : Prop :=
  ∀ h,M.le h (suc M nl)→strict M (suc M ns) h→¬Pl (inCol M q h)

theorem common_pair_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q ns nl T t h a : M.Num) (Ps Pl : M.Num→Prop) (H : CommonFields M q ns nl T Ps Pl)
    (ht : M.le t M.one) (hh : M.le h T) :
    PairRead M Pl (cellCol M q nl T t h) a ↔ PairRead M Ps (cellCol M q ns T t h) a := by
  let BF:=basic_facts M HV s
  have h0 := H (.cell t h M.zero) ⟨ht,hh,BF.B9 _⟩
  have h1 := H (.cell t h M.one) ⟨ht,hh,le_refl BF _⟩
  simp only [addr,BF.B3] at h0
  change (Pl (suc M (cellCol M q nl T t h)) ↔ Ps (suc M (cellCol M q ns T t h))) at h1
  simp only [PairRead,h0,h1]

/-- Same actual selector (including same scanned raw symbol) selects the
    same fixed native source rule after host extension below shorter wall. -/
theorem selected_host_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q ns nl T i : M.Num) (Fs Fl : M.Str) (Ps Pl : M.Num→Prop) (S : Selector M)
    (hn : M.le ns nl) (hwall : strict M S.h (suc M ns))
    (hInput : ∀ j,strict M j ns→(M.bit j Fs ↔ M.bit j Fl))
    (H : CommonFields M q ns nl T Ps Pl)
    (hS : Selected M q ns T i Fs Ps S) : Selected M q nl T i Fl Pl S := by
  let BF:=basic_facts M HV s
  obtain ⟨hc,hcB,hh,hhB,h0i,h0T,h0B,h1i,h1T,h1B,hli,hlT,hlB,hSym,ha,hd0,hD0,hd1,hD1⟩:=hS
  refine ⟨hc,(H (.state S.c) hc).mpr hcB,le_trans BF HV s _ _ _ hh (suc_le_suc BF _ _ hn),
    (H (.input S.h) hh).mpr hhB,h0i,h0T,(H (.head M.zero S.h0) ⟨BF.B9 _,h0T⟩).mpr h0B,
    h1i,h1T,(H (.head M.one S.h1) ⟨le_refl BF _,h1T⟩).mpr h1B,hli,hlT,(H (.outLen S.l) hlT).mpr hlB,
    (symbol_short_transfer M HV s ns nl S.h S.insym Fs Fl hn hwall hInput).mp hSym,ha,hd0,
    (common_pair_transfer M HV s q ns nl T M.zero S.h0 S.d0 Ps Pl H (BF.B9 _) h0T).mpr hD0,hd1,
    (common_pair_transfer M HV s q ns nl T M.one S.h1 S.d1 Ps Pl H (le_refl BF _) h1T).mpr hD1⟩

/-- Genuine source row and entire selected plan remain valid. Only the
    input head's right-wall test changes; current head lies below both walls. -/
theorem plan_host_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (C : Code) (ns nl : M.Num) (S : Selector M) (P : Plan M)
    (hn : M.le ns nl) (hwall : strict M S.h (suc M ns)) (H : PlanFor M C ns S P) :
    PlanFor M C nl S P := by
  let BF:=basic_facts M HV s
  exact ⟨H.1,(move_short_transfer M HV s (suc M ns) (suc M nl) S.h P.h P.rule.inAct
    (suc_le_suc BF _ _ hn) hwall).mp H.2.1,H.2.2⟩

theorem plan_bounds_host_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (C : Code) (ns nl i : M.Num) (P : Plan M) (hn : M.le ns nl)
    (H : PlanBounds M C ns i P) : PlanBounds M C nl i P := by
  let BF:=basic_facts M HV s
  exact ⟨H.1,le_trans BF HV s _ _ _ H.2.1 (suc_le_suc BF _ _ hn),H.2.2⟩

/-- Every old common field computes exactly the same next truth value;
    the old read in a cell/output bit is transported by typed correspondence. -/
theorem fieldTruth_common_host (M : Model) (q ns nl T : M.Num) (S : Selector M) (P : Plan M)
    (Ps Pl : M.Num→Prop) (H : CommonFields M q ns nl T Ps Pl) (f : Field M) (hf : Well M q ns T f) :
    FieldTruth M q nl T S P Pl f ↔ FieldTruth M q ns T S P Ps f := by
  classical
  have he := H f hf
  cases f <;> simp only [FieldTruth,he]

/-- The exact full larger-layout next-field update follows from actual
    short next-field updates and zero new input coordinates, using the
    same genuine plan. No new input symbol ever needs to be supplied. -/
theorem field_step_host_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q ns nl T : M.Num) (S : Selector M) (P : Plan M)
    (Ps Pl Qs Ql : M.Num→Prop)
    (Hp : CommonFields M q ns nl T Ps Pl) (Hq : CommonFields M q ns nl T Qs Ql)
    (Hextra : ExtraInputZero M q ns nl Ql) (hP : M.le P.h (suc M ns))
    (Hstep : ∀ f,Well M q ns T f→(Qs (addr M q ns T f) ↔ FieldTruth M q ns T S P Ps f)) :
    ∀ f,Well M q nl T f→(Ql (addr M q nl T f) ↔ FieldTruth M q nl T S P Pl f) := by
  classical
  let BF:=basic_facts M HV s
  have common (f : Field M) (hf : Well M q ns T f) :
      Ql (addr M q nl T f) ↔ FieldTruth M q nl T S P Pl f :=
    (Hq f hf).trans ((Hstep f hf).trans (fieldTruth_common_host M q ns nl T S P Ps Pl Hp f hf).symm)
  intro f hf
  cases f with
  | state c=>exact common _ hf
  | head j h=>exact common _ hf
  | cell j h b=>exact common _ hf
  | outLen l=>exact common _ hf
  | outBit l=>exact common _ hf
  | input h=>
    by_cases he : M.le h (suc M ns)
    · exact common _ he
    · have hgt : strict M (suc M ns) h := by
        refine ⟨(BF.B10 _ _).resolve_right he,?_⟩
        intro e;exact he (e ▸ le_refl BF _)
      have hZ:=Hextra h hf hgt
      have hne : h≠P.h := fun e=>he (e ▸ hP)
      exact ⟨fun h=>False.elim (hZ h),fun h=>False.elim (hne h)⟩

/-- A full actual native chronological step repacks into a larger host
    preserving the exact selected rule, plan, bounds and every next-field
    truth. The short head's elapsed-time bound is the sole wall condition. -/
theorem native_step_host_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (C : Code) (ns nl T i : M.Num) (Fs Fl : M.Str)
    (S : Selector M) (P : Plan M) (Ps Pl Qs Ql : M.Num→Prop)
    (hn : M.le ns nl) (hi : strict M i T) (hT : M.le T (suc M ns))
    (hHead : M.le S.h i) (hInput : ∀ j,strict M j ns→(M.bit j Fs ↔ M.bit j Fl))
    (Hp : CommonFields M (nv M C.q) ns nl T Ps Pl)
    (Hq : CommonFields M (nv M C.q) ns nl T Qs Ql)
    (Hextra : ExtraInputZero M (nv M C.q) ns nl Ql)
    (hS : Selected M (nv M C.q) ns T i Fs Ps S)
    (hPlan : PlanFor M C ns S P) (hB : PlanBounds M C ns i P)
    (Hstep : ∀ f,Well M (nv M C.q) ns T f→
      (Qs (addr M (nv M C.q) ns T f) ↔ FieldTruth M (nv M C.q) ns T S P Ps f)) :
    Selected M (nv M C.q) nl T i Fl Pl S ∧ PlanFor M C nl S P ∧ PlanBounds M C nl i P ∧
    ∀ f,Well M (nv M C.q) nl T f→(Ql (addr M (nv M C.q) nl T f) ↔ FieldTruth M (nv M C.q) nl T S P Pl f) := by
  let BF:=basic_facts M HV s
  have hw := le_strict_trans BF HV s _ _ _ hHead (strict_le_trans BF HV s _ _ _ hi hT)
  exact ⟨selected_host_transfer M HV s _ _ _ _ _ _ _ _ _ S hn hw hInput Hp hS,
    plan_host_transfer M HV s C ns nl S P hn hw hPlan,
    plan_bounds_host_transfer M HV s C ns nl i P hn hB,
    field_step_host_transfer M HV s _ _ _ _ S P _ _ _ _ Hp Hq Hextra hB.2.1 Hstep⟩

end ATGPaperIIINativeHostStepTransfer
#print axioms ATGPaperIIINativeHostStepTransfer.common_pair_transfer
#print axioms ATGPaperIIINativeHostStepTransfer.selected_host_transfer
#print axioms ATGPaperIIINativeHostStepTransfer.plan_host_transfer
#print axioms ATGPaperIIINativeHostStepTransfer.plan_bounds_host_transfer
#print axioms ATGPaperIIINativeHostStepTransfer.fieldTruth_common_host
#print axioms ATGPaperIIINativeHostStepTransfer.field_step_host_transfer
#print axioms ATGPaperIIINativeHostStepTransfer.native_step_host_transfer
