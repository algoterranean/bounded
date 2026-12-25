import GuardedFiniteEffectivity
import GuardedBaseEnumeration

/-! Concrete bounded dovetail for finite intersections of Gödel
enumerations. This is actual computational closure of c.e. sets;
the separate proof-enumeration/completeness interface remains explicit. -/
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def meetEmit (c d : Nat.Partrec.Code) (j : Nat) : Option Nat :=
  let a:=baseAxiomEmit c j.unpair.1
  let b:=baseAxiomEmit d j.unpair.2
  if a=b then a else none

theorem meetEmit_prim (c d : Nat.Partrec.Code) : Primrec (meetEmit c d) := by
  have ha := (baseAxiomEmit_prim c).comp (Primrec.fst.comp Primrec.unpair)
  have hb := (baseAxiomEmit_prim d).comp (Primrec.snd.comp Primrec.unpair)
  exact Primrec.ite (Primrec.eq.comp ha hb) ha (Primrec.const _)

theorem meetEmit_exact (c d : Nat.Partrec.Code) (z : FullFormula) :
    (∃ j,meetEmit c d j=some (godelFull z)) ↔
      (∃ i,godelFull z∈c.eval i) ∧ (∃ i,godelFull z∈d.eval i) := by
  rw [←baseAxiomEmit_exact c z,←baseAxiomEmit_exact d z]
  constructor
  · rintro ⟨j,hj⟩
    unfold meetEmit at hj
    dsimp only at hj
    split at hj
    · rename_i he
      exact ⟨⟨j.unpair.1,hj⟩,⟨j.unpair.2,he.symm.trans hj⟩⟩
    · simp at hj
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨Nat.pair i j,by simp [meetEmit,Nat.unpair_pair,hi,hj]⟩

theorem godelEnumerable_inter (A B : Theory) (ha:GodelEnumerable A) (hb:GodelEnumerable B) :
    GodelEnumerable (fun z=>A z∧B z) := by
  obtain ⟨c,hc⟩:=ha
  obtain ⟨d,hd⟩:=hb
  have hp : Partrec (fun j=>(meetEmit c d j : Part Nat)) :=
    Computable.ofOption (meetEmit_prim c d).to_comp
  obtain ⟨e,he⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨e,fun z=>?_⟩
  change (A z ∧ B z) ↔ _
  rw [hc,hd,←meetEmit_exact c d z]
  simp only [he,Part.mem_coe,Option.mem_def]

theorem godelEnumerable_univ : GodelEnumerable (fun _=>True) := by
  refine ⟨Nat.Partrec.Code.id,fun z=>?_⟩
  simp only [Nat.Partrec.Code.eval_id,Part.mem_some_iff,true_iff]
  exact ⟨godelFull z,rfl⟩

theorem godelEnumerable_finite_inter {I : Type*} (S : Finset I) (T : I→Theory)
    (h : ∀ i∈S,GodelEnumerable (T i)) :
    GodelEnumerable (fun z=>∀ i∈S,T i z) := by
  classical
  induction S using Finset.induction_on with
  | empty=>simpa using godelEnumerable_univ
  | insert i S hi ih=>
    have hi' := h i (Finset.mem_insert_self ..)
    have hS := ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
    have he : (fun z=>∀ j∈insert i S,T j z) = (fun z=>T i z∧∀ j∈S,T j z) := by
      funext z
      apply propext
      simp
    rw [he]
    exact godelEnumerable_inter _ _ hi' hS

theorem finite_common_godelEnumerable {I : Type*} [Fintype I] (p q : Nat)
    (u : I→ResourcePoint) (h : ∀ i,GodelEnumerable (mixedPointTheory p q (u i))) :
    GodelEnumerable (compactCommon p q (Set.range u)) := by
  classical
  have hE:=godelEnumerable_finite_inter Finset.univ (fun i=>mixedPointTheory p q (u i))
    (fun i _=>h i)
  have he : compactCommon p q (Set.range u) =
      (fun z=>∀ i∈(Finset.univ : Finset I),mixedPointTheory p q (u i) z) := by
    funext z
    apply propext
    simp [compactCommon]
  rwa [←he] at hE

/-- Exact equivalence relative to the explicitly specified point
consequence enumeration property (not assumed from complexity or
from semantic equivalence). -/
theorem finite_antichain_effective_iff_of_point_enum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin n→ResourcePoint)
    (hu : ∀ i,0<(u i).1 ∧ 0<(u i).2 ∧ (u i).1<1 ∧ (u i).2<1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2))
    (hPoint : ∀ v : ResourcePoint,properPoint v→CEParetoCut v.1→CEParetoCut v.2→
      GodelEnumerable (mixedPointTheory p q v)) :
    GodelEnumerable (compactCommon p q (Set.range u)) ↔
      ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 := by
  constructor
  · exact finite_antichain_cuts_recov p q hpq u hu hs ht
  · intro h
    exact finite_common_godelEnumerable p q u (fun i=>hPoint (u i)
      ⟨(hu i).1,(hu i).2.1,(hu i).2.2.1.le,(hu i).2.2.2.le⟩ (h i).1 (h i).2)

/-- The point enumeration property follows from the two separately
named usual effective-FOL and semantic-completeness interfaces,
using the actual prime-only model equivalent axiomatization.
No uniform variable-modulus code enumerator is silently assumed. -/
theorem finite_antichain_effective_iff_of_FOL (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n : Nat} (u : Fin n→ResourcePoint)
    (hu : ∀ i,0<(u i).1 ∧ 0<(u i).2 ∧ (u i).1<1 ∧ (u i).2<1)
    (hs : StrictMono (fun i=>(u i).1)) (ht : StrictAnti (fun i=>(u i).2))
    (hFO : ∀ T : Theory,GodelEnumerable T→GodelEnumerable (semanticClosed T))
    (hComplete : ∀ v : ResourcePoint,properPoint v→
      semanticClosed (closedTwoPrime p q v.1 v.2 0)=mixedPointTheory p q v) :
    GodelEnumerable (compactCommon p q (Set.range u)) ↔
      ∀ j,CEParetoCut (u j).1 ∧ CEParetoCut (u j).2 := by
  apply finite_antichain_effective_iff_of_point_enum p q hpq u hu hs ht
  intro v hv h₁ h₂
  have hE:=hFO _ (primeOnly_godelEnumerable p q closedV0_godelEnumerable h₁ h₂)
  rwa [primeOnly_semantic_equiv p q v.1 v.2,hComplete v hv] at hE

#print axioms meetEmit_prim
#print axioms meetEmit_exact
#print axioms godelEnumerable_inter
#print axioms godelEnumerable_univ
#print axioms godelEnumerable_finite_inter
#print axioms finite_common_godelEnumerable
#print axioms finite_antichain_effective_iff_of_point_enum
#print axioms finite_antichain_effective_iff_of_FOL
end
end ATG.GuardedResourcePrograms
