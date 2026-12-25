import PaperIHardJointCofinal
import PaperIHardSeedGrowth
import PaperIHardSubpowerCap
import PaperIPMMHardFiniteBudget
import PaperIOrdinaryUDecStandard

/-! The same actual hard PMM generator, reserved appointments, named
hull and verified lower/terminal failure jointly satisfy all literal
separately fixed subpower grants. Neither cofinality nor growth is
assumed after extracting a seed. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedSubpowerDiagonal
open PaperI.AdviceTheory PaperI.AdviceGrant PaperI.OrdinaryVerifier
open PaperI.OrdinaryUDecStandard
open PaperI.PMM
noncomputable section
set_option maxHeartbeats 1800000

theorem hardCap_seed_dominates (a : Nat) (x : Nat→HardPoint) (ts : Nat→List Nat)
    (hx:∀ i,i≤(x i).t) (g : Formula) (d : Nat) :
    let G:=hardAdviceSeed 1 hardCap (fun x=>2^((a+2)*x.t)) (fun x=>joined x.layout) HardPoint.metadata x ts
    ∀ᶠ i in (U : Filter Nat),chosenEnvelope g ((G.host i+2)^d)≤G.cap (G.host i) := by
  obtain ⟨V,hV⟩:=hardCap_dominates g d
  apply (eventually_above V).mono
  intro i hi
  have ht:V≤(a+2)*(x i).t := hi.le.trans ((hx i).trans (by nlinarith))
  exact hV _ ht

/-- Preserve the exact seed, cofinality, original path omission and
metadata, so that further literal consequences use precisely this model. -/
theorem actual_hard_subpower_seed :
    ∃ a : Nat,∃ x : Nat→HardPoint,∃ ts : Nat→List Nat,
      (∀ i,i≤(x i).t) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤(x i).time) ∧
      let G:=hardAdviceSeed 1 hardCap (fun x=>2^((a+2)*x.t)) (fun x=>joined x.layout) HardPoint.metadata x ts
      PathOmission G (fun i=>(x i).layout) ∧
      Satisfies (hull G) (theory 1 subpowerGuards) ∧
      (∀ ν s,¬Holds (hull G) ν s OrdinaryUDecFormula ∧ ¬Holds (hull G) ν s OrdinaryTDecFormula) ∧
      (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (LowerExpanded d)) := by
  obtain ⟨a,ha⟩:=joinedLength_exp
  have hf:=hardFinite_at_length_exponent hardCap hardCap_small_every_host a ha
  obtain ⟨x,ts,hx,hlen,hb,ho,hU,hLower⟩:=actual_hard_joint_cofinal hardCap (fun x=>2^((a+2)*x.t)) hf
  let G:=hardAdviceSeed 1 hardCap (fun x=>2^((a+2)*x.t)) (fun x=>joined x.layout) HardPoint.metadata x ts
  have hgrowth:=hard_seed_growth_of_length_bound hardCap a ha x ts hx hb
  have hcap : ∀ g,subpowerGuards g→CapAdequate G g := by
    intro g hg
    exact adequate_of_envelope G hgrowth g (chosenEnvelope g) (chosenEnvelope_correct g hg)
      (hardCap_seed_dominates a x ts hx g)
  exact ⟨a,x,ts,hx,hlen,hb,ho,hull_satisfies_theory G (by change 0<1;decide) subpowerGuards hcap,hU,hLower⟩

theorem actual_hard_subpower_model :
    ∃ G : AdviceSeed,G.m=1 ∧ Satisfies (hull G) (theory 1 subpowerGuards) ∧
      (∀ ν s,¬Holds (hull G) ν s OrdinaryUDecFormula ∧ ¬Holds (hull G) ν s OrdinaryTDecFormula) ∧
      (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (LowerExpanded d)) := by
  obtain ⟨a,x,ts,hx,hlen,hb,ho,hT,hU,hL⟩:=actual_hard_subpower_seed
  exact ⟨hardAdviceSeed 1 hardCap (fun x=>2^((a+2)*x.t)) (fun x=>joined x.layout) HardPoint.metadata x ts,rfl,hT,hU,hL⟩

theorem hard_subpower_joint_nonproof :
    ¬Provable (theory 1 subpowerGuards) OrdinaryUDecFormula ∧
    ¬Provable (theory 1 subpowerGuards) OrdinaryTDecFormula ∧
    ∀ d≥2,¬Provable (theory 1 subpowerGuards) (LowerExpanded d) := by
  obtain ⟨G,hm,hT,hU,hL⟩:=actual_hard_subpower_model
  let n : NEnv (hull G):=fun _=>(hull G).zero
  let s : SEnv (hull G):=fun _=>defaultStr G
  exact ⟨countermodel_nonproof _ hT n s (hU n s).1,
    countermodel_nonproof _ hT n s (hU n s).2,
    fun d hd=>countermodel_nonproof _ hT n s (hL d hd n s)⟩

theorem hard_subpower_ordinary_UDec_independent :
    ¬Provable (theory 1 subpowerGuards) OrdinaryUDecFormula ∧
    ¬Provable (theory 1 subpowerGuards) (.not OrdinaryUDecFormula) := by
  let n : NEnv stdCanonical:=fun _=>stdCanonical.zero
  let s : SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
  exact ⟨hard_subpower_joint_nonproof.1,
    fun d=>theorem_sound d _ (std_satisfies_theory 1 (by decide) subpowerGuards) n s (standard_ordinary_UDec n s)⟩

#print axioms hardCap_seed_dominates
#print axioms actual_hard_subpower_seed
#print axioms actual_hard_subpower_model
#print axioms hard_subpower_joint_nonproof
#print axioms hard_subpower_ordinary_UDec_independent
end
end PaperI.HardNative
