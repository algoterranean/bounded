import GuardedParetoApproximation
import PaperIIICNBareNative

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIICNBareNative
noncomputable section

/-- Prime-only closed axiom presentation of the zero-general-baseline
    mixed theory. Every fixed prime-power grant is a semantic consequence
    of its corresponding p or q grant in bare V0. -/
def primeOnlyClosed (p q : Nat) (s t : ℝ) (z : FullFormula) : Prop :=
  closedSeed V0.Axiom z ∨
    (∃ a d : Nat,0<a ∧ a<d ∧ rate a d<s ∧ z=universalClose (guardedNativeGrant a d p)) ∨
    (∃ a d : Nat,0<a ∧ a<d ∧ rate a d<t ∧ z=universalClose (guardedNativeGrant a d q))

theorem primeOnly_models_iff (M : Model) (p q : Nat) [Fact p.Prime] [Fact q.Prime] (s t : ℝ) :
    Satisfies M (primeOnlyClosed p q s t) ↔ Satisfies M (closedTwoPrime p q s t 0) := by
  constructor
  · intro h
    apply closedSeed_satisfies
    have hV : Satisfies M V0.Axiom := (closedSeed_models_iff M V0.Axiom).mp (fun z hz=>h z (Or.inl hz))
    intro z hz n ss
    rcases hz with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
    · exact hV _ hv n ss
    · have h₀ : ∀ n : NEnv M,∀ ss : SEnv M,Holds M n ss (guardedNativeGrant a d p) := by
        intro n ss
        exact universalClose_elim M _ n n ss ss
          (h _ (Or.inr (Or.inl ⟨a,d,ha,had,hr,rfl⟩)) n ss)
      have hpow := (pureNative_power M hV p k a d (Fact.out : p.Prime).pos).mpr h₀
      exact hpow n ss
    · have h₀ : ∀ n : NEnv M,∀ ss : SEnv M,Holds M n ss (guardedNativeGrant a d q) := by
        intro n ss
        exact universalClose_elim M _ n n ss ss
          (h _ (Or.inr (Or.inr ⟨a,d,ha,had,hr,rfl⟩)) n ss)
      have hpow := (pureNative_power M hV q k a d (Fact.out : q.Prime).pos).mpr h₀
      exact hpow n ss
    · exact False.elim ((not_lt_of_ge (rate_pos ha hd).le) hr)
  · intro h z hz n ss
    rcases hz with ⟨w,hw,rfl⟩|⟨a,d,ha,had,hr,rfl⟩|⟨a,d,ha,had,hr,rfl⟩
    · exact h _ ⟨w,Or.inl hw,rfl⟩ n ss
    · exact h _ ⟨_,Or.inr (Or.inl ⟨a,d,0,ha,ha.trans had,had,hr,by simp only [Nat.zero_add,pow_one]⟩),rfl⟩ n ss
    · exact h _ ⟨_,Or.inr (Or.inr (Or.inl ⟨a,d,0,ha,ha.trans had,had,hr,by simp only [Nat.zero_add,pow_one]⟩)),rfl⟩ n ss

theorem primeOnly_semantic_equiv (p q : Nat) [Fact p.Prime] [Fact q.Prime] (s t : ℝ) :
    semanticClosed (primeOnlyClosed p q s t)=semanticClosed (closedTwoPrime p q s t 0) := by
  funext z
  apply propext
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨hz,fun M HM=>h M ((primeOnly_models_iff M p q s t).mpr HM)⟩
  · rintro ⟨hz,h⟩
    exact ⟨hz,fun M HM=>h M ((primeOnly_models_iff M p q s t).mp HM)⟩

def primeAxiomEmit (c : Nat.Partrec.Code) (m : Nat) (j : Nat) : Option Nat :=
  let ad := j.unpair.1.unpair
  if 0<ad.1 ∧ ad.1<ad.2 ∧ (Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome
  then some (godelFull (universalClose (guardedNativeGrant ad.1 ad.2 m))) else none

theorem primeAxiomEmit_prim (c : Nat.Partrec.Code) (m : Nat) : Primrec (primeAxiomEmit c m) := by
  have hpair : Primrec (fun j : Nat=>j.unpair.1) := Primrec.fst.comp Primrec.unpair
  have htime : Primrec (fun j : Nat=>j.unpair.2) := Primrec.snd.comp Primrec.unpair
  have had := Primrec.unpair.comp hpair
  have ha := Primrec.fst.comp had
  have hd := Primrec.snd.comp had
  have hp : PrimrecPred (fun j : Nat=>0<j.unpair.1.unpair.1) := Primrec.nat_lt.comp (Primrec.const 0) ha
  have hl : PrimrecPred (fun j : Nat=>j.unpair.1.unpair.1<j.unpair.1.unpair.2) := Primrec.nat_lt.comp ha hd
  have hEval := Nat.Partrec.Code.primrec_evaln.comp ((htime.pair (Primrec.const c)).pair hpair)
  have hh : PrimrecPred (fun j : Nat=>(Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome = true) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp hEval).of_eq (fun j=>by simp))
  exact Primrec.ite (hp.and (hl.and hh)) (Primrec.option_some.comp ((closedProbe_prim m).comp had)) (Primrec.const _)

theorem primeAxiomEmit_exact (c : Nat.Partrec.Code) (m : Nat) (s : ℝ)
    (hc : ∀ a d,0<a→a<d→
      ((∃ k,(Nat.Partrec.Code.evaln k c (Nat.pair a d)).isSome)↔rate a d<s))
    (z : FullFormula) :
    (∃ j,primeAxiomEmit c m j=some (godelFull z)) ↔
    ∃ a d,0<a ∧ a<d ∧ rate a d<s ∧ z=universalClose (guardedNativeGrant a d m) := by
  constructor
  · rintro ⟨j,hj⟩
    unfold primeAxiomEmit at hj
    dsimp only at hj
    split at hj
    · rename_i hh
      let a:=j.unpair.1.unpair.1
      let d:=j.unpair.1.unpair.2
      have hpair : Nat.pair a d=j.unpair.1 := Nat.pair_unpair _
      have hr := (hc a d hh.1 hh.2.1).mp ⟨j.unpair.2,by rw [hpair];exact hh.2.2⟩
      exact ⟨a,d,hh.1,hh.2.1,hr,godelFull_injective (Option.some.inj hj).symm⟩
    · simp at hj
  · rintro ⟨a,d,ha,had,hr,rfl⟩
    obtain ⟨k,hk⟩ := (hc a d ha had).mpr hr
    exact ⟨Nat.pair (Nat.pair a d) k,by simp [primeAxiomEmit,Nat.unpair_pair,ha,had,hk]⟩

def baseAxiomEmit (c : Nat.Partrec.Code) (j : Nat) : Option Nat :=
  Nat.Partrec.Code.evaln j.unpair.1 c j.unpair.2

theorem baseAxiomEmit_prim (c : Nat.Partrec.Code) : Primrec (baseAxiomEmit c) :=
  Nat.Partrec.Code.primrec_evaln.comp (((Primrec.fst.comp Primrec.unpair).pair
    (Primrec.const c)).pair (Primrec.snd.comp Primrec.unpair))

theorem baseAxiomEmit_exact (c : Nat.Partrec.Code) (z : FullFormula) :
    (∃ j,baseAxiomEmit c j=some (godelFull z)) ↔ ∃ n,godelFull z∈c.eval n := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j.unpair.2,Nat.Partrec.Code.evaln_complete.mpr ⟨j.unpair.1,hj⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩ := Nat.Partrec.Code.evaln_complete.mp hn
    exact ⟨Nat.pair k n,by simpa [baseAxiomEmit,Nat.unpair_pair] using hk⟩

def combinedAxiomEmit (c₀ c₁ c₂ : Nat.Partrec.Code) (p q : Nat) (j : Nat) : Option Nat :=
  if j.unpair.1=0 then baseAxiomEmit c₀ j.unpair.2
  else if j.unpair.1=1 then primeAxiomEmit c₁ p j.unpair.2
  else primeAxiomEmit c₂ q j.unpair.2

theorem combinedAxiomEmit_prim (c₀ c₁ c₂ : Nat.Partrec.Code) (p q : Nat) :
    Primrec (combinedAxiomEmit c₀ c₁ c₂ p q) := by
  have htag := Primrec.fst.comp Primrec.unpair
  have hi := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) ((baseAxiomEmit_prim c₀).comp hi)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) ((primeAxiomEmit_prim c₁ p).comp hi)
      ((primeAxiomEmit_prim c₂ q).comp hi))

theorem primeOnly_godelEnumerable (p q : Nat) {s t : ℝ}
    (hV : GodelEnumerable (closedSeed V0.Axiom)) (hs : CEParetoCut s) (ht : CEParetoCut t) :
    GodelEnumerable (primeOnlyClosed p q s t) := by
  obtain ⟨c₀,hc₀⟩ := hV
  obtain ⟨c₁,hc₁⟩ := cut_machine_code hs
  obtain ⟨c₂,hc₂⟩ := cut_machine_code ht
  have hpart : Partrec (fun j => (combinedAxiomEmit c₀ c₁ c₂ p q j : Part Nat)) :=
    Computable.ofOption (combinedAxiomEmit_prim c₀ c₁ c₂ p q).to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hpart)
  refine ⟨c,?_⟩
  intro z
  simp only [hc,Part.mem_coe,Option.mem_def]
  constructor
  · rintro (h|h|h)
    · obtain ⟨j,hj⟩ := (baseAxiomEmit_exact c₀ z).mpr ((hc₀ z).mp h)
      exact ⟨Nat.pair 0 j,by simp [combinedAxiomEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩ := (primeAxiomEmit_exact c₁ p s hc₁ z).mpr h
      exact ⟨Nat.pair 1 j,by simp [combinedAxiomEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩ := (primeAxiomEmit_exact c₂ q t hc₂ z).mpr h
      exact ⟨Nat.pair 2 j,by simp [combinedAxiomEmit,Nat.unpair_pair,hj]⟩
  · rintro ⟨j,hj⟩
    unfold combinedAxiomEmit at hj
    split at hj
    · exact Or.inl ((hc₀ z).mpr ((baseAxiomEmit_exact c₀ z).mp ⟨_,hj⟩))
    · split at hj
      · exact Or.inr (Or.inl ((primeAxiomEmit_exact c₁ p s hc₁ z).mp ⟨_,hj⟩))
      · exact Or.inr (Or.inr ((primeAxiomEmit_exact c₂ q t hc₂ z).mp ⟨_,hj⟩))

/-- Semantic c.e. alternative presentation of the mixed zero-baseline
    theory from c.e. lower cuts, relative only to an effective listing
    of the usual fixed closed V0 base in this explicit Gödel syntax. -/
theorem ceCuts_semantic_presentation_relative_base (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (x : ParetoParameter) (hV : GodelEnumerable (closedSeed V0.Axiom))
    (h₁ : CEParetoCut (1-x.val)) (h₂ : CEParetoCut x.val) :
    ∃ T : Theory,GodelEnumerable T ∧ semanticClosed T=semanticMixedPareto p q x := by
  exact ⟨primeOnlyClosed p q (1-x.val) x.val,primeOnly_godelEnumerable p q hV h₁ h₂,
    primeOnly_semantic_equiv p q _ _⟩

#print axioms primeOnly_models_iff
#print axioms primeOnly_semantic_equiv
#print axioms primeAxiomEmit_prim
#print axioms primeAxiomEmit_exact
#print axioms baseAxiomEmit_prim
#print axioms baseAxiomEmit_exact
#print axioms combinedAxiomEmit_prim
#print axioms primeOnly_godelEnumerable
#print axioms ceCuts_semantic_presentation_relative_base
end
end ATG.GuardedResourcePrograms
