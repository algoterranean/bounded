import GuardedVariableProbeCode
import GuardedFiniteComplete
import GuardedActualProofEnumeration
import GuardedCompactEffective
import GuardedOrdinaryRectCover

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Exact enumeration of every actual positive prime power grant, not just
a single prime's semantically equivalent scheme. -/
def powerAxiomEmit (c : Nat.Partrec.Code) (p : Nat) (j : Nat) : Option Nat :=
  let k := j.unpair.1
  let y := j.unpair.2
  let ad := y.unpair.1.unpair
  if 0<ad.1 ∧ ad.1<ad.2 ∧ (Nat.Partrec.Code.evaln y.unpair.2 c y.unpair.1).isSome
  then some (variableClosedCode (ad,p^(k+1))) else none

theorem powerAxiomEmit_prim (c : Nat.Partrec.Code) (p : Nat) : Primrec (powerAxiomEmit c p) := by
  have hk : Primrec (fun j:Nat=>j.unpair.1) := Primrec.fst.comp Primrec.unpair
  have hy : Primrec (fun j:Nat=>j.unpair.2) := Primrec.snd.comp Primrec.unpair
  have hi := Primrec.fst.comp (Primrec.unpair.comp hy)
  have ht := Primrec.snd.comp (Primrec.unpair.comp hy)
  have had := Primrec.unpair.comp hi
  have ha := Primrec.fst.comp had
  have hd := Primrec.snd.comp had
  have hp := Primrec.nat_lt.comp (Primrec.const 0) ha
  have hl := Primrec.nat_lt.comp ha hd
  have hEval := Nat.Partrec.Code.primrec_evaln.comp ((ht.pair (Primrec.const c)).pair hi)
  have hh : PrimrecPred (fun j : Nat=>(Nat.Partrec.Code.evaln j.unpair.2.unpair.2 c j.unpair.2.unpair.1).isSome = true) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp hEval).of_eq (fun j=>by simp))
  have hm := natPow_prim.comp (Primrec.const p) (Primrec.succ.comp hk)
  exact Primrec.ite (hp.and (hl.and hh))
    (Primrec.option_some.comp (variableClosedCode_prim.comp (had.pair hm))) (Primrec.const _)

theorem powerAxiomEmit_exact (c : Nat.Partrec.Code) (p : Nat) (s : ℝ)
    (hc : ∀ a d,0<a→a<d→
      ((∃ k,(Nat.Partrec.Code.evaln k c (Nat.pair a d)).isSome)↔rate a d<s))
    (z : FullFormula) :
    (∃ j,powerAxiomEmit c p j=some (godelFull z)) ↔
      ∃ a d k,0<a ∧ a<d ∧ rate a d<s ∧ z=universalClose (guardedNativeGrant a d (p^(k+1))) := by
  constructor
  · rintro ⟨j,hj⟩
    unfold powerAxiomEmit at hj
    dsimp only at hj
    split at hj
    · rename_i hh
      let a:=j.unpair.2.unpair.1.unpair.1
      let d:=j.unpair.2.unpair.1.unpair.2
      have hpair : Nat.pair a d=j.unpair.2.unpair.1 := Nat.pair_unpair _
      have hr := (hc a d hh.1 hh.2.1).mp ⟨j.unpair.2.unpair.2,by rw [hpair];exact hh.2.2⟩
      rw [variableClosedCode_exact] at hj
      exact ⟨a,d,j.unpair.1,hh.1,hh.2.1,hr,godelFull_injective (Option.some.inj hj).symm⟩
    · simp at hj
  · rintro ⟨a,d,k,ha,had,hr,rfl⟩
    obtain ⟨t,ht⟩ := (hc a d ha had).mpr hr
    exact ⟨Nat.pair k (Nat.pair (Nat.pair a d) t),by
      simp [powerAxiomEmit,Nat.unpair_pair,ha,had,ht,variableClosedCode_exact]⟩

def combinedPowerEmit (c₀ c₁ c₂ : Nat.Partrec.Code) (p q : Nat) (j : Nat) : Option Nat :=
  if j.unpair.1=0 then baseAxiomEmit c₀ j.unpair.2
  else if j.unpair.1=1 then powerAxiomEmit c₁ p j.unpair.2
  else powerAxiomEmit c₂ q j.unpair.2

theorem combinedPowerEmit_prim (c₀ c₁ c₂ : Nat.Partrec.Code) (p q : Nat) : Primrec (combinedPowerEmit c₀ c₁ c₂ p q) := by
  have htag := Primrec.fst.comp Primrec.unpair
  have hi := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) ((baseAxiomEmit_prim c₀).comp hi)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) ((powerAxiomEmit_prim c₁ p).comp hi)
      ((powerAxiomEmit_prim c₂ q).comp hi))

theorem closedTwoPrime_zero_exact (p q : Nat) (s t : ℝ) (z : FullFormula) :
    closedTwoPrime p q s t 0 z ↔ closedSeed V0.Axiom z ∨
      (∃ a d k,0<a ∧ a<d ∧ rate a d<s ∧ z=universalClose (guardedNativeGrant a d (p^(k+1)))) ∨
      (∃ a d k,0<a ∧ a<d ∧ rate a d<t ∧ z=universalClose (guardedNativeGrant a d (q^(k+1)))) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases hw with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hp,rfl⟩
    · exact Or.inl ⟨_,hv,rfl⟩
    · exact Or.inr (Or.inl ⟨a,d,k,ha,had,hr,rfl⟩)
    · exact Or.inr (Or.inr ⟨a,d,k,ha,had,hr,rfl⟩)
    · exact False.elim ((not_lt_of_ge (rate_pos ha hd).le) hr)
  · rintro (⟨w,hw,rfl⟩|⟨a,d,k,ha,had,hr,rfl⟩|⟨a,d,k,ha,had,hr,rfl⟩)
    · exact ⟨_,Or.inl hw,rfl⟩
    · exact ⟨_,Or.inr (Or.inl ⟨a,d,k,ha,ha.trans had,had,hr,rfl⟩),rfl⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,ha.trans had,had,hr,rfl⟩)),rfl⟩

theorem closedTwoPrime_godelEnumerable (p q : Nat) {s t : ℝ}
    (hs : CEParetoCut s) (ht : CEParetoCut t) : GodelEnumerable (closedTwoPrime p q s t 0) := by
  obtain ⟨c₀,hc₀⟩ := closedV0_godelEnumerable
  obtain ⟨c₁,hc₁⟩ := cut_machine_code hs
  obtain ⟨c₂,hc₂⟩ := cut_machine_code ht
  have hpart : Partrec (fun j => (combinedPowerEmit c₀ c₁ c₂ p q j : Part Nat)) :=
    Computable.ofOption (combinedPowerEmit_prim c₀ c₁ c₂ p q).to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hpart)
  refine ⟨c,?_⟩
  intro z
  simp only [hc,Part.mem_coe,Option.mem_def,closedTwoPrime_zero_exact]
  constructor
  · rintro (h|h|h)
    · obtain ⟨j,hj⟩ := (baseAxiomEmit_exact c₀ z).mpr ((hc₀ z).mp h)
      exact ⟨Nat.pair 0 j,by simp [combinedPowerEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩ := (powerAxiomEmit_exact c₁ p s hc₁ z).mpr h
      exact ⟨Nat.pair 1 j,by simp [combinedPowerEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩ := (powerAxiomEmit_exact c₂ q t hc₂ z).mpr h
      exact ⟨Nat.pair 2 j,by simp [combinedPowerEmit,Nat.unpair_pair,hj]⟩
  · rintro ⟨j,hj⟩
    unfold combinedPowerEmit at hj
    split at hj
    · exact Or.inl ((hc₀ z).mpr ((baseAxiomEmit_exact c₀ z).mp ⟨_,hj⟩))
    · split at hj
      · exact Or.inr (Or.inl ((powerAxiomEmit_exact c₁ p s hc₁ z).mp ⟨_,hj⟩))
      · exact Or.inr (Or.inr ((powerAxiomEmit_exact c₂ q t hc₂ z).mp ⟨_,hj⟩))

/-- No semantic completeness interface: enumerate the actual full closed
prime-power axioms and use the checked custom proof enumerator. -/
theorem mixedPoint_godelEnumerable (p q : Nat) (u : ResourcePoint)
    (hs : CEParetoCut u.1) (ht : CEParetoCut u.2) : GodelEnumerable (mixedPointTheory p q u) :=
  actual_syntactic_enum _ (closedTwoPrime_godelEnumerable p q hs ht)

theorem finite_antichain_axiomatizable_exact (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin (n+1)→ResourcePoint)
    (hu : ∀ i,0<(u i).1 ∧ 0<(u i).2 ∧ (u i).1<1 ∧ (u i).2<1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2)) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q (Set.range u)) ↔
      ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 :=
  finite_antichain_axiomatizable_iff p q hpq u hu hs ht actual_syntactic_enum
    (fun v _ h₁ h₂=>mixedPoint_godelEnumerable p q v h₁ h₂)

#print axioms powerAxiomEmit_prim
#print axioms powerAxiomEmit_exact
#print axioms closedTwoPrime_godelEnumerable
#print axioms finite_antichain_axiomatizable_exact
end
end ATG.GuardedResourcePrograms
