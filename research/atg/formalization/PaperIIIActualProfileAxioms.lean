import PaperIIIActualProfileEffectivity
import GuardedPowerAxiomEnumeration

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIICNBareNative
noncomputable section

def grantCut (G:Nat→Nat→FullFormula) (s:ℝ) (z:FullFormula) : Prop :=
  ∃ a d:Nat,0<a ∧ a<d ∧ rate a d<s ∧ z=G a d

def grantCutEmit (c:Nat.Partrec.Code) (G:Nat→Nat→FullFormula) (j:Nat) : Option Nat :=
  let ad:=j.unpair.1.unpair
  if 0<ad.1 ∧ ad.1<ad.2 ∧ (Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome
  then some (godelFull (G ad.1 ad.2)) else none

theorem grantCutEmit_prim (c:Nat.Partrec.Code) (G:Nat→Nat→FullFormula)
    (hG:Primrec (fun ad:Nat×Nat=>godelFull (G ad.1 ad.2))) : Primrec (grantCutEmit c G) := by
  have hpair:Primrec (fun j:Nat=>j.unpair):=Primrec.unpair
  have had:=Primrec.unpair.comp (Primrec.fst.comp hpair)
  have hpos:=Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp had)
  have hlt:=Primrec.nat_lt.comp (Primrec.fst.comp had) (Primrec.snd.comp had)
  have hEval:=Nat.Partrec.Code.primrec_evaln.comp (((Primrec.snd.comp hpair).pair (Primrec.const c)).pair (Primrec.fst.comp hpair))
  have hP:PrimrecPred (fun j:Nat=>(Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp hEval).of_eq (fun j=>by simp))
  exact Primrec.ite (hpos.and (hlt.and hP)) (Primrec.option_some.comp (hG.comp had)) (Primrec.const _)

theorem grantCutEmit_exact (c:Nat.Partrec.Code) (G:Nat→Nat→FullFormula) (s:ℝ)
    (hc:∀ a d,0<a→a<d→((∃ k,(Nat.Partrec.Code.evaln k c (Nat.pair a d)).isSome)↔rate a d<s))
    (z:FullFormula) :
    (∃ j,grantCutEmit c G j=some (godelFull z)) ↔ grantCut G s z := by
  constructor
  · rintro ⟨j,hj⟩
    unfold grantCutEmit at hj
    dsimp only at hj
    split at hj
    · rename_i hh
      let a:=j.unpair.1.unpair.1
      let d:=j.unpair.1.unpair.2
      have hpair:Nat.pair a d=j.unpair.1:=Nat.pair_unpair _
      have hr:=(hc a d hh.1 hh.2.1).mp ⟨j.unpair.2,by rw [hpair]; exact hh.2.2⟩
      exact ⟨a,d,hh.1,hh.2.1,hr,godelFull_injective (Option.some.inj hj).symm⟩
    · simp at hj
  · rintro ⟨a,d,ha,had,hr,rfl⟩
    obtain ⟨k,hk⟩:=(hc a d ha had).mpr hr
    exact ⟨Nat.pair (Nat.pair a d) k,by simp [grantCutEmit,Nat.unpair_pair,ha,had,hk]⟩

theorem grantCut_enum (G:Nat→Nat→FullFormula) (s:ℝ)
    (hG:Primrec (fun ad:Nat×Nat=>godelFull (G ad.1 ad.2))) (hs:CEParetoCut s) :
    GodelEnumerable (grantCut G s) := by
  obtain ⟨c,hc⟩:=cut_machine_code hs
  have hp:Partrec (fun j=>(grantCutEmit c G j:Part Nat)):=
    Computable.ofOption (grantCutEmit_prim c G hG).to_comp
  obtain ⟨k,hk⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨k,fun z=>?_⟩
  rw [←grantCutEmit_exact c G s hc z]
  simp only [hk,Part.mem_coe,Option.mem_def]

def unionEmit (c d:Nat.Partrec.Code) (j:Nat) : Option Nat :=
  if j.unpair.1=0 then baseAxiomEmit c j.unpair.2 else baseAxiomEmit d j.unpair.2

theorem unionEmit_prim (c d:Nat.Partrec.Code) : Primrec (unionEmit c d) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
    ((baseAxiomEmit_prim c).comp (Primrec.snd.comp Primrec.unpair))
    ((baseAxiomEmit_prim d).comp (Primrec.snd.comp Primrec.unpair))

theorem enum_or (A D:Theory) (hA:GodelEnumerable A) (hD:GodelEnumerable D) :
    GodelEnumerable (fun z=>A z∨D z) := by
  obtain ⟨c,hc⟩:=hA
  obtain ⟨d,hd⟩:=hD
  have hp:Partrec (fun j=>(unionEmit c d j:Part Nat)):=Computable.ofOption (unionEmit_prim c d).to_comp
  obtain ⟨k,hk⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨k,fun z=>?_⟩
  simp only [hk,Part.mem_coe,Option.mem_def]
  constructor
  · rintro (h|h)
    · obtain ⟨j,hj⟩:=(baseAxiomEmit_exact c z).mpr ((hc z).mp h)
      exact ⟨Nat.pair 0 j,by simp [unionEmit,Nat.unpair_pair,hj]⟩
    · obtain ⟨j,hj⟩:=(baseAxiomEmit_exact d z).mpr ((hd z).mp h)
      exact ⟨Nat.pair 1 j,by simp [unionEmit,Nat.unpair_pair,hj]⟩
  · rintro ⟨j,hj⟩
    unfold unionEmit at hj
    split at hj
    · exact Or.inl ((hc z).mpr ((baseAxiomEmit_exact c z).mp ⟨_,hj⟩))
    · exact Or.inr ((hd z).mpr ((baseAxiomEmit_exact d z).mp ⟨_,hj⟩))

/-- Prime-only effective source with the actual interpreter baseline.
    Closing V0 axiom instances explicitly changes no consequences. -/
def primeFiniteSeed (P:Finset Nat) (s:Nat→ℝ) (b:ℝ) (z:FullFormula) : Prop :=
  closedSeed V0.Axiom z ∨
  (∃ r∈P,grantCut (fun a d=>guardedNativeGrant a d r) (s r) z) ∨ grantCut BGrant b z

theorem primeFiniteSeed_models_iff (M:Model) (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (hP:∀ r∈P,Nat.Prime r) :
    Satisfies M (primeFiniteSeed P s b) ↔ Satisfies M (finitePrimeCut P s b) := by
  constructor
  · intro H z hz
    have HV:Satisfies M V0.Axiom := (closedSeed_models_iff M _).mp (fun w hw=>H w (Or.inl hw))
    rcases hz with hv|⟨r,hr,a,d,k,ha,hd,had,hrate,rfl⟩|⟨a,d,ha,hd,had,hrate,rfl⟩
    · exact HV z hv
    · have Hbase:=H _ (Or.inr (Or.inl ⟨r,hr,a,d,ha,had,hrate,rfl⟩))
      exact (pureNative_power M HV r k a d (hP r hr).pos).mpr Hbase
    · exact H _ (Or.inr (Or.inr ⟨a,d,ha,had,hrate,rfl⟩))
  · intro H z hz
    rcases hz with hv|⟨r,hr,a,d,ha,had,hrate,rfl⟩|⟨a,d,ha,had,hrate,rfl⟩
    · exact closedSeed_satisfies M _ (fun w hw=>H w (Or.inl hw)) z hv
    · exact H _ (Or.inr (Or.inl ⟨r,hr,a,d,0,ha,ha.trans had,had,hrate,by simp⟩))
    · exact H _ (Or.inr (Or.inr ⟨a,d,ha,ha.trans had,had,hrate,rfl⟩))

theorem finite_axis_enum (P:Finset Nat) (s:Nat→ℝ)
    (hs:∀ r∈P,CEParetoCut (s r)) :
    GodelEnumerable (fun z=>∃ r∈P,grantCut (fun a d=>guardedNativeGrant a d r) (s r) z) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have hp : Partrec (fun _ : Nat => (none : Option Nat) : Nat →. Nat) := Computable.ofOption (Primrec.const none).to_comp
    obtain ⟨c,hc⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp)
    refine ⟨c,fun z=>?_⟩
    simp [hc]
  | insert r P hnot ih =>
    have ha:=grantCut_enum (fun a d=>guardedNativeGrant a d r) (s r) (godelGrant_prim r) (hs r (by simp))
    have hb:=ih (fun j hj=>hs j (by simp [hj]))
    have h:=enum_or _ _ ha hb
    convert h using 1
    funext z
    apply propext
    simp [Finset.mem_insert,exists_eq_or_imp]

theorem primeFiniteSeed_enum (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (hs:∀ r∈P,CEParetoCut (s r)) (hb:CEParetoCut b) :
    GodelEnumerable (primeFiniteSeed P s b) :=
  enum_or _ _ closedV0_godelEnumerable (enum_or _ _ (finite_axis_enum P s hs)
    (grantCut_enum BGrant b godelBGrant_prim hb))

theorem finitePrime_profile_ce_iff (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (hP:∀ r∈P,Nat.Prime r) (hs:∀ r∈P,0≤s r ∧ s r≤1) (hb:0≤b) (hb1:b≤1) :
    (∃ T:Theory,GodelEnumerable T ∧ ∀ z,Provable T z↔Provable (finitePrimeCut P s b) z) ↔
      (∀ r∈P,CEParetoCut (profileMod (finitePrimeCut P s b) r)) ∧ CEParetoCut (profileB (finitePrimeCut P s b)) := by
  constructor
  · rintro ⟨T,hT,hEq⟩
    have H:=finitePrime_profile_ce_necessary P s b T hT hEq
    exact ⟨fun r _=>H.1 r,H.2⟩
  · rintro ⟨Hm,Hb⟩
    let T:=finitePrimeCut P s b
    refine ⟨primeFiniteSeed P (profileMod T) (profileB T),
      primeFiniteSeed_enum P (profileMod T) (profileB T) Hm Hb,?_⟩
    intro z
    exact (ATGPaperIIIInterpreterSchedule.actual_theory_equivalence
        (fun M=>primeFiniteSeed_models_iff M P (profileMod T) (profileB T) hP) z).trans
      (finitePrime_profile_eq P s b hP hs hb hb1 z).symm

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.grantCutEmit_prim
#print axioms ATGPaperIIIActualMixedCut.grantCutEmit_exact
#print axioms ATGPaperIIIActualMixedCut.grantCut_enum
#print axioms ATGPaperIIIActualMixedCut.unionEmit_prim
#print axioms ATGPaperIIIActualMixedCut.enum_or
#print axioms ATGPaperIIIActualMixedCut.primeFiniteSeed_models_iff
#print axioms ATGPaperIIIActualMixedCut.finite_axis_enum

#print axioms ATGPaperIIIActualMixedCut.primeFiniteSeed_enum
#print axioms ATGPaperIIIActualMixedCut.finitePrime_profile_ce_iff
