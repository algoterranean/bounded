import PaperIDFAProofTransfer
import PaperIDFAErrorIndependence
import PaperIOrdinaryInterpreterTransfer

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.GuardedAdviceHull ATG.GuardedAdviceSeedModel
open ATG.GuardedSubpowerDiagonal ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open PaperI.AdviceTheory PaperI.OrdinaryInterpreterTransfer
noncomputable section
set_option maxHeartbeats 2500000

def NguyenIndependent (T : Theory) : Prop :=
  ¬Provable T ngSinglePATHFormula∧¬Provable T (.not ngSinglePATHFormula)

def DFAIndependent (T : Theory) : Prop := AllErrorIndependent T∧NguyenIndependent T

theorem standard_nguyen (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s ngSinglePATHFormula :=
  (literal_nguyen_iff_onehot stdCanonical std_satisfies_V0 n s).mpr
    (standard_literal_error_truth n s).2.2.2.2

theorem nguyen_nonproof_each_prime (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ¬Provable (theory p subpowerGuards) ngSinglePATHFormula := by
  obtain ⟨G,_,hT,hNo⟩:=actual_dfa_mod_countermodel p q hpq
  let n:NEnv (hull G):=fun _=>(hull G).zero
  let s:SEnv (hull G):=fun _=>defaultStr G
  have hV:=actual_satisfies_V0 G
  have hRun:¬Holds (hull G) n s RUNFormula := fun H=>hNo ((run_sentence_sem _ _ _).mp H)
  have hN : ¬Holds (hull G) n s ngSinglePATHFormula := by
    intro H
    exact hRun ((literal_all_error_reversals _ hV n s).2.2.2.mpr
      ((literal_nguyen_iff_onehot _ hV n s).mp H))
  exact countermodel_nonproof _ hT n s hN

theorem nguyen_every_prime_independent (p : Nat) [Fact p.Prime] :
    NguyenIndependent (theory p subpowerGuards) := by
  refine ⟨?_,?_⟩
  · by_cases hp:p=2
    · letI:Fact (Nat.Prime 3):=⟨by decide⟩
      exact nguyen_nonproof_each_prime p 3 (by omega)
    · letI:Fact (Nat.Prime 2):=⟨by decide⟩
      exact nguyen_nonproof_each_prime p 2 hp
  · let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ (std_satisfies_theory p (Fact.out:Nat.Prime p).pos subpowerGuards)
      n s (fun h=>h (standard_nguyen n s))

theorem all_dfa_every_prime_independent (p : Nat) [Fact p.Prime] :
    DFAIndependent (theory p subpowerGuards) :=
  ⟨actual_dfa_every_prime_independent p,nguyen_every_prime_independent p⟩

theorem dfa_independent_proof_subset {T U : Theory}
    (hTU : ∀ p,T p→Provable U p) (hU : DFAIndependent U) : DFAIndependent T := by
  obtain ⟨⟨⟨hnFin,hnL,hn2m,hnR,hnS⟩,hpFin,hpL,hp2m,hpR,hpS⟩,hnN,hpN⟩:=hU
  exact ⟨⟨⟨fun h=>hnFin (derives_replace hTU h),fun h=>hnL (derives_replace hTU h),
    fun h=>hn2m (derives_replace hTU h),fun h=>hnR (derives_replace hTU h),fun h=>hnS (derives_replace hTU h)⟩,
    fun h=>hpFin (derives_replace hTU h),fun h=>hpL (derives_replace hTU h),
    fun h=>hp2m (derives_replace hTU h),fun h=>hpR (derives_replace hTU h),
    fun h=>hpS (derives_replace hTU h)⟩,
    fun h=>hnN (derives_replace hTU h),fun h=>hpN (derives_replace hTU h)⟩

theorem dfa_independent_axiom_subset {T U : Theory}
    (hTU : ∀ p,T p→U p) (hU : DFAIndependent U) : DFAIndependent T :=
  dfa_independent_proof_subset (fun p h=>.axiomOf (hTU p h)) hU

theorem dfa_anchored_union_independent (p : Nat) [Fact p.Prime] :
    DFAIndependent (anchoredProperUnion p) :=
  dfa_independent_proof_subset (anchoredProperUnion_axiom_subpower p) (all_dfa_every_prime_independent p)

theorem dfa_anchored_stage_independent (p a d : Nat) [Fact p.Prime] (ha:0<a) (had:a<d) :
    DFAIndependent (anchoredStage p a d) :=
  dfa_independent_axiom_subset (anchoredStage_in_union p a d ha had) (dfa_anchored_union_independent p)

theorem dfa_bare_stage_independent (a d : Nat) (ha:0<a) (had:a<d) :
    DFAIndependent (interpreterStage a d) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply dfa_independent_axiom_subset _ (dfa_anchored_stage_independent 2 a d ha had)
  intro p hp
  rcases hp with h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem dfa_V0_independent : DFAIndependent V0.Axiom := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact dfa_independent_axiom_subset (fun z hz=>show theory 2 subpowerGuards z from Or.inl hz)
    (all_dfa_every_prime_independent 2)

#print axioms standard_nguyen
#print axioms nguyen_nonproof_each_prime
#print axioms nguyen_every_prime_independent
#print axioms all_dfa_every_prime_independent
#print axioms dfa_independent_proof_subset
#print axioms dfa_independent_axiom_subset
#print axioms dfa_anchored_union_independent
#print axioms dfa_anchored_stage_independent
#print axioms dfa_bare_stage_independent
#print axioms dfa_V0_independent
end
end PaperI.RelDFA
