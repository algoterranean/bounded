import PAUltra2613
namespace ATG.PAResearch.L2613
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2597
open Arithmetic (feval push)
open Filter
open scoped Filter
set_option maxHeartbeats 1600000

-- Exactly the true universal finite-test assertions of L2597.
def TrueGuard := {f:DFormula // Nonempty (Paid f) ∧ NoViolation StandardNat f}

def joined : List TrueGuard→DFormula
  | []=>.neg (.eq .zero .zero)
  | g::gs=>dor g.val (joined gs)

noncomputable def joinedPaid (l:List TrueGuard):Paid (joined l) :=
  match l with
  | []=>.neg (.eq .zero .zero)
  | g::gs=>.or (Classical.choice g.property.1) (joinedPaid gs)

theorem joinedTrue (l:List TrueGuard):NoViolation StandardNat (joined l) := by
  induction l with
  | nil=>intro x h;exact h rfl
  | cons g gs ih=>
    intro x h
    unfold Violates joined at h
    rcases (Arithmetic.dor_eval _ _ _ _).mp h with hg|hgs
    · exact g.property.2 x hg
    · exact ih x hgs

theorem joinedMember (M:Arithmetic) (l:List TrueGuard)
    (h:NoViolation M (joined l)) (g:TrueGuard) (hg:g∈l):NoViolation M g.val := by
  induction l with
  | nil=>simp at hg
  | cons a l ih=>
    rcases List.mem_cons.mp hg with rfl|hg
    · intro x hx
      exact h x ((Arithmetic.dor_eval _ _ _ _).mpr (Or.inl hx))
    · apply ih _ hg
      intro x hx
      exact h x ((Arithmetic.dor_eval _ _ _ _).mpr (Or.inr hx))

theorem finite_positive (h:PaidEscape) (s:Finset TrueGuard):
    ∃M:Arithmetic.{0},ModelsPA M∧(∀g∈s,NoViolation M g.val)∧∃ρ:M.Env,feval M ρ PA_TDec := by
  classical
  obtain ⟨M,PM,hg,ρ,hp⟩:=paid_escape_guard_positive (joinedPaid s.toList) (joinedTrue s.toList) h
  exact ⟨M,PM,fun g hg'=>joinedMember M s.toList hg g (Finset.mem_toList.mpr hg'),ρ,hp⟩

noncomputable def component (h:PaidEscape) (s:Finset TrueGuard):Arithmetic.{0}:=
  Classical.choose (finite_positive h s)
theorem component_PA (h:PaidEscape) (s:Finset TrueGuard):ModelsPA (component h s):=
  (Classical.choose_spec (finite_positive h s)).1
theorem component_guard (h:PaidEscape) (s:Finset TrueGuard) (g:TrueGuard) (hg:g∈s):
    NoViolation (component h s) g.val :=
  (Classical.choose_spec (finite_positive h s)).2.1 g hg
noncomputable def component_env (h:PaidEscape) (s:Finset TrueGuard):Arithmetic.Env (component h s):=
  Classical.choose (Classical.choose_spec (finite_positive h s)).2.2
theorem component_positive (h:PaidEscape) (s:Finset TrueGuard):
    feval (component h s) (component_env h s) PA_TDec:=
  Classical.choose_spec (Classical.choose_spec (finite_positive h s)).2.2

noncomputable def tailUltra : Ultrafilter (Finset TrueGuard):=
  Ultrafilter.of (Filter.atTop : Filter (Finset TrueGuard))

theorem guard_eventually (g:TrueGuard):∀ᶠ s in (tailUltra : Filter (Finset TrueGuard)),g∈s:=by
  classical
  unfold tailUltra
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  exact Filter.eventually_atTop.2 ⟨{g},fun s hs=>hs (Finset.mem_singleton_self g)⟩

-- Single genuine PA model for D and all true paid-universal assertions
-- simultaneously, using the actual DFormula ultraproduct, not an
-- assumption of their joint consistency.
theorem all_guards_positive (h:PaidEscape):
    ∃M:Arithmetic.{0},ModelsPA M∧(∀g:TrueGuard,NoViolation M g.val)∧∃ρ:M.Env,feval M ρ PA_TDec := by
  classical
  let U:=tailUltra
  let A:=component h
  let M:=ultraArithmetic U A
  refine ⟨M,ultra_PA U A (component_PA h),?_,?_⟩
  · intro g x hx
    obtain ⟨r,rfl⟩:=Quotient.exists_rep x
    have hlarge:∀ᶠ s in (U : Filter (Finset TrueGuard)),g∈s:=guard_eventually g
    have hneg:∀ᶠ s in (U : Filter (Finset TrueGuard)),¬feval (A s) (push (r s) (fun _=>(A s).zero)) g.val :=
      hlarge.mono (fun s hs=>component_guard h s g hs (r s))
    let env:Nat→∀s,(A s).α := pushProd A r (fun _ s=>(A s).zero)
    have hneg':∀ᶠ s in (U : Filter (Finset TrueGuard)),feval (A s) (coordEnv A env s) (.neg g.val):=by
      simpa only [env,←push_coord,Arithmetic.feval] using hneg
    have hmodel:feval M (mkEnv U A env) (.neg g.val):=(formula_los U A _ _).mpr hneg'
    change ¬feval M (mkEnv U A env) g.val at hmodel
    rw [show env=pushProd A r (fun _ s=>(A s).zero) from rfl,←push_mk] at hmodel
    exact hmodel hx
  · let r:Nat→∀s,(A s).α := fun j s=>component_env h s j
    refine ⟨mkEnv U A r,(formula_los U A _ _).mpr ?_⟩
    exact Filter.Eventually.of_forall (fun s=>component_positive h s)

#print axioms joinedTrue
#print axioms joinedMember
#print axioms finite_positive
#print axioms guard_eventually
#print axioms all_guards_positive
end ATG.PAResearch.L2613
