import PaperIDFAFullReversals
import PaperIDFAModRun
import GuardedSubpowerWholeTheory

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.GuardedAdviceSeedModel ATG.GuardedAdviceAppointment ATG.GuardedSquareSeed
open ATG.GuardedSubpowerDiagonal ATG.GuardedAdviceModClosure ATGPaperIIIModTheory
open PaperI.SubpowerAvoidance PaperI.AdviceGrant PaperI.AdviceTheory
open ATG.StandardV0
noncomputable section
set_option maxHeartbeats 2000000

def AllErrors (T : Theory) : Prop :=
  ¬Provable T WFinFormula∧¬Provable T (WLFormula false)∧¬Provable T (WLFormula true)∧
    ¬Provable T RUNFormula∧¬Provable T SinglePathFormula

theorem actual_dfa_mod_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ∃ G : AdviceSeed,G.m=p∧Satisfies (hull G) (theory p subpowerGuards)∧
      ¬ RUN (hull G) := by
  let H:=diagonalCap guardSample
  have hH:SubpowerCap H := diagonalCap_subpower guardSample guardSample_subpower
  obtain ⟨x,ts,hx,_,ha,hfail,_⟩:=sq_genuine_seed p q H (actual_square_finite p q hpq H hH) (fun _ _=>[])
  let G:=sqSeed p H x ts
  have hg:=sq_growth p H x ts hx ha
  have hm:0<G.m := (Fact.out : Nat.Prime p).pos
  have hcap : ∀ g,subpowerGuards g→CapAdequate G g := by
    intro g hg'
    exact adequate_of_envelope G hg g (chosenEnvelope g) (chosenEnvelope_correct g hg') (sq_cap_chosen p x ts hx g)
  have hT:=hull_satisfies_theory G hm subpowerGuards hcap
  have hV:=actual_satisfies_V0 G
  have hNo:=sq_omission p H (Fact.out:Nat.Prime q).pos x ts hx hfail
  refine ⟨G,rfl,hT,?_⟩
  intro R
  exact hNo (run_implies_mod (hull G) hV R q (Fact.out:Nat.Prime q).pos
    (fun _=>namedNum G (sqRProg q)) (fun _=>inputStr G))

theorem actual_dfa_all_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    AllErrors (theory p subpowerGuards) := by
  obtain ⟨G,_,hT,hNo⟩:=actual_dfa_mod_countermodel p q hpq
  let n:NEnv (hull G):=fun _=>(hull G).zero
  let s:SEnv (hull G):=fun _=>defaultStr G
  have hV:=actual_satisfies_V0 G
  have hR:¬Holds (hull G) n s RUNFormula := fun H=>hNo ((run_sentence_sem _ _ _).mp H)
  have h:=literal_all_error_reversals (hull G) hV n s
  exact ⟨countermodel_nonproof _ hT n s (fun H=>hR (h.1.mp H)),
    countermodel_nonproof _ hT n s (fun H=>hR (h.2.1.mp H)),
    countermodel_nonproof _ hT n s (fun H=>hR (h.2.2.1.mp H)),
    countermodel_nonproof _ hT n s hR,
    countermodel_nonproof _ hT n s (fun H=>hR (h.2.2.2.mpr H))⟩

theorem actual_dfa_every_prime_nonproof (p : Nat) [Fact p.Prime] :
    AllErrors (theory p subpowerGuards) := by
  by_cases h:p=2
  · letI:Fact (Nat.Prime 3):=⟨by decide⟩
    exact actual_dfa_all_nonproof p 3 (by omega)
  · letI:Fact (Nat.Prime 2):=⟨by decide⟩
    exact actual_dfa_all_nonproof p 2 h

def AllErrorIndependent (T : Theory) : Prop :=
  AllErrors T∧¬Provable T (.not WFinFormula)∧¬Provable T (.not (WLFormula false))∧
    ¬Provable T (.not (WLFormula true))∧¬Provable T (.not RUNFormula)∧¬Provable T (.not SinglePathFormula)

theorem actual_dfa_every_prime_independent (p : Nat) [Fact p.Prime] :
    AllErrorIndependent (theory p subpowerGuards) := by
  let n:NEnv stdCanonical:=fun _=>stdCanonical.zero
  let s:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
  have hS:=standard_literal_error_truth n s
  have hT:=PaperI.AdviceTheory.std_satisfies_theory p (Fact.out:Nat.Prime p).pos subpowerGuards
  exact ⟨actual_dfa_every_prime_nonproof p,
    countermodel_nonproof _ hT n s (fun h=>h hS.1),
    countermodel_nonproof _ hT n s (fun h=>h hS.2.1),
    countermodel_nonproof _ hT n s (fun h=>h hS.2.2.1),
    countermodel_nonproof _ hT n s (fun h=>h hS.2.2.2.1),
    countermodel_nonproof _ hT n s (fun h=>h hS.2.2.2.2)⟩

#print axioms actual_dfa_mod_countermodel
#print axioms actual_dfa_all_nonproof
#print axioms actual_dfa_every_prime_nonproof
#print axioms actual_dfa_every_prime_independent
end
end PaperI.RelDFA
