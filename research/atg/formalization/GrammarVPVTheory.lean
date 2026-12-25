import GrammarVPVAxiomSchemas

/-! The expanded literal universal axiom theory. It includes every
instance of the CN 8.2 axiom families for actual formed operation
interpretations. Allowing arbitrary already-bounded operation symbols
and open matrices makes this a universal semantic superlanguage of
the inductively formed CN vocabulary. -/
namespace ATG.GrammarVPVTheory
open ATG.GrammarVPVSorted ATG.GrammarVPVLanguage ATG.GrammarVPVNamed
open ATG.GrammarVPVSchemes ATG.GrammarVPVBase ATG.GrammarVPVAxiomSchemas
noncomputable section

inductive Axiom : Universal→Prop where
  | basicOf (p : Matrix Ctx) (hp : p∈basic) : Axiom ⟨4,Ctx,p⟩
  | comprehension {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg) :
      Axiom ⟨k+1,prepend arg,A537 p t⟩
  | minimization {k : Nat} {arg : Fin k→Ty} (p : Matrix (prepend arg)) (t : Base arg) :
      Axiom ⟨k+1,prepend arg,A538 p t⟩
  | recursionBase {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
      (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) :
      Axiom ⟨k+1,prepend arg,recZero g h t⟩
  | recursionStep {k : Nat} {arg : Fin k→Ty} (g : Op k arg Ty.str)
      (h : Op (k+2) (StepCtx arg) Ty.str) (t : Base (prepend arg)) :
      Axiom ⟨k+1,prepend arg,recStep g h t⟩

def VPVExpanded : Set Universal := {a | Axiom a}

theorem axiom_standard (a : Universal) (h : Axiom a) : TrueStd a := by
  cases h with
  | basicOf p hp => exact basic_std p hp
  | comprehension p t => exact A537_std p t
  | minimization p t => exact A538_std p t
  | recursionBase g h t => exact recZero_std g h t
  | recursionStep g h t => exact recStep_std g h t

theorem axiom_cut (a : Universal) (h : Axiom a) : TrueCut a :=
  true_universal_cut a (axiom_standard a h)

theorem expanded_models_std : ModelsStd VPVExpanded := axiom_standard
theorem expanded_models_cut : ModelsCut VPVExpanded := axiom_cut

/-- Exact sorted N_term truth contrast in two actual models of every
literal CN-definition-schema instance above. -/
theorem expanded_independent :
    ModelsStd VPVExpanded ∧ ModelsCut VPVExpanded ∧
    truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) N_term ∧
    ¬ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) N_term :=
  sorted_independence _ expanded_models_std

/-- Choosing a different bound exponent or different formation symbol
for the same actual standard operation does not alter its quotient
interpretation. This is important for actual Cobham name realizations. -/
theorem capply_extensional {k : Nat} {arg : Fin k→Ty} {res : Ty}
    (f g : Op k arg res) (h : ∀ x,f.run x=g.run x)
    (x : (j : Fin k)→CutCar (arg j)) : capply f x=capply g x := by
  apply Subtype.ext
  change qapply f _=qapply g _
  unfold qapply
  congr 1
  funext i
  exact h _

/-- Mathematical interpretation corollary: any literal CN vocabulary
realized by these standard operations has universal axioms from this
checked family, or equivalently any actual standard-true translated
universal axioms. The same two concrete models give non-derivability
for any separately sound proof calculus. -/
theorem nonproof_of_sound
    (Proves : Set Universal→Formula EmptyCtx→Prop)
    (soundStd : ∀ T p,ModelsStd T→Proves T p→truth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) p)
    (soundCut : ∀ T p,ModelsCut T→Proves T p→ctruth (arg:=EmptyCtx) (fun j=>Fin.elim0 j) p) :
    ¬Proves VPVExpanded N_term ∧ ¬Proves VPVExpanded (Formula.neg N_term) := by
  exact ⟨fun h=>expanded_independent.2.2.2 (soundCut _ _ expanded_models_cut h),
    fun h=>(soundStd _ _ expanded_models_std h) expanded_independent.2.2.1⟩

#print axioms axiom_standard
#print axioms axiom_cut
#print axioms expanded_models_std
#print axioms expanded_models_cut
#print axioms expanded_independent
#print axioms capply_extensional
#print axioms nonproof_of_sound
end
end ATG.GrammarVPVTheory
