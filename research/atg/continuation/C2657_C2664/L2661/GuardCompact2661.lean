import StrongMajorant2653
namespace ATG.PAResearch.L2661
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597 ATG.PAResearch.L2613 ATG.PAResearch.L2621
open Arithmetic (feval push)
open Filter
open scoped Filter
set_option maxHeartbeats 1500000

-- Generalize the existing tail-ultrafilter proof from D to any literal
-- arithmetic sentence with the free parameter tail set to zero.
-- Each guard countermodel may be different.
def GuardCountermodels (F:DFormula):Prop :=
  ∀g:TrueGuard,∃M:Arithmetic.{0},ModelsPA M∧NoViolation M g.val∧
    ¬feval M (fun _=>M.zero) F

theorem finite_guard_countermodel {F:DFormula} (h:GuardCountermodels F)
    (s:Finset TrueGuard):
    ∃M:Arithmetic.{0},ModelsPA M∧(∀g∈s,NoViolation M g.val)∧
      ¬feval M (fun _=>M.zero) F:=by
  classical
  obtain ⟨M,PM,hg,hF⟩:=h ⟨joined s.toList,⟨⟨joinedPaid s.toList⟩,joinedTrue s.toList⟩⟩
  exact ⟨M,PM,fun g hg'=>joinedMember M s.toList hg g (Finset.mem_toList.mpr hg'),hF⟩

noncomputable def counter_component {F:DFormula} (h:GuardCountermodels F)
    (s:Finset TrueGuard):Arithmetic.{0}:=
  Classical.choose (finite_guard_countermodel h s)

theorem counter_component_PA {F:DFormula} (h:GuardCountermodels F) (s:Finset TrueGuard):
    ModelsPA (counter_component h s):=
  (Classical.choose_spec (finite_guard_countermodel h s)).1

theorem counter_component_guard {F:DFormula} (h:GuardCountermodels F) (s:Finset TrueGuard)
    (g:TrueGuard) (hg:g∈s):NoViolation (counter_component h s) g.val:=
  (Classical.choose_spec (finite_guard_countermodel h s)).2.1 g hg

theorem counter_component_false {F:DFormula} (h:GuardCountermodels F) (s:Finset TrueGuard):
    ¬feval (counter_component h s) (fun _=>(counter_component h s).zero) F:=
  (Classical.choose_spec (finite_guard_countermodel h s)).2.2

theorem all_guard_countermodel {F:DFormula} (h:GuardCountermodels F):
    ∃M:Arithmetic.{0},ModelsPA M∧(∀g:TrueGuard,NoViolation M g.val)∧
      ¬feval M (fun _=>M.zero) F:=by
  classical
  let U:=tailUltra
  let A:=counter_component h
  let M:=ultraArithmetic U A
  refine ⟨M,ultra_PA U A (counter_component_PA h),?_,?_⟩
  · intro g x hx
    obtain ⟨r,rfl⟩:=Quotient.exists_rep x
    have hlarge:∀ᶠ s in (U : Filter (Finset TrueGuard)),g∈s:=guard_eventually g
    have hn:∀ᶠ s in (U : Filter (Finset TrueGuard)),¬feval (A s) (push (r s) (fun _=>(A s).zero)) g.val :=
      hlarge.mono (fun s hs=>counter_component_guard h s g hs (r s))
    let env:Nat→∀s,(A s).α:=pushProd A r (fun _ s=>(A s).zero)
    have hn':∀ᶠ s in (U : Filter (Finset TrueGuard)),feval (A s) (coordEnv A env s) (.neg g.val):=by
      simpa only [env,←push_coord,Arithmetic.feval] using hn
    have hm:feval M (mkEnv U A env) (.neg g.val):=(formula_los U A _ _).mpr hn'
    change ¬feval M (mkEnv U A env) g.val at hm
    rw [show env=pushProd A r (fun _ s=>(A s).zero) from rfl,←push_mk] at hm
    exact hm hx
  · let env:Nat→∀s,(A s).α:=fun _ s=>(A s).zero
    have hn:∀ᶠ s in (U : Filter (Finset TrueGuard)),feval (A s) (coordEnv A env s) (.neg F):=
      Filter.Eventually.of_forall (counter_component_false h)
    have hm:feval M (mkEnv U A env) (.neg F):=(formula_los U A _ _).mpr hn
    exact hm

theorem truePi1_countermodel_of_each_guard {F:DFormula} (h:GuardCountermodels F):
    ∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧¬feval M (fun _=>M.zero) F:=by
  obtain ⟨M,PM,hg,hf⟩:=all_guard_countermodel h
  refine ⟨M,PM,?_,hf⟩
  rintro k f ⟨pf⟩ hs
  have hstd:NoViolation StandardNat (counterGuard k f):=
    (universal_iff_noCounter StandardNat StandardNat_PA k f).mp hs
  exact (universal_iff_noCounter M PM k f).mpr
    (hg ⟨counterGuard k f,⟨⟨paidCounter (purePaid pf) k⟩,hstd⟩⟩)

-- If a sentence holds in every PA+true Π1 model, a single standard-true
-- paid universal guard suffices for it in PA; finite character checked
-- via the literal actual arithmetic ultraproduct, not assumed.
theorem sufficient_single_guard (F:DFormula)
    (h:∀M:Arithmetic.{0},ModelsPA M→TruePi1Model M→feval M (fun _=>M.zero) F):
    ∃g:TrueGuard,∀M:Arithmetic.{0},ModelsPA M→NoViolation M g.val→feval M (fun _=>M.zero) F:=by
  classical
  by_contra hn
  have hc:GuardCountermodels F:=by
    intro g
    by_contra hnone
    apply hn
    refine ⟨g,?_⟩
    intro M PM hg
    by_contra hf
    exact hnone ⟨M,PM,hg,hf⟩
  obtain ⟨M,PM,hπ,hf⟩:=truePi1_countermodel_of_each_guard hc
  exact hf (h M PM hπ)

#print axioms finite_guard_countermodel
#print axioms all_guard_countermodel
#print axioms truePi1_countermodel_of_each_guard
#print axioms sufficient_single_guard
end ATG.PAResearch.L2661
