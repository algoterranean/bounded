import PaperIIActualTotalModel
/-! Literal first-order sentence with explicit bounded-variable indices and
unrestricted quantifiers on the tagged standard/source universe.
The native terminal predicates themselves guard all argument sorts. -/
namespace ATG.PaperII.ActualTotalSentence
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull ATG.PaperII.FirstOrderHull
open ATG.PaperII.ActualTotalModel
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped FirstOrder
noncomputable section
abbrev Bits := PaperI.Native.Bits
variable (S : Signature)

def atom {k n : Nat} (r : (Fin k→Val)→Prop) (ix : Fin k→Fin n) :
    (Lang S).BoundedFormula Empty n := .rel r (fun j=>.var (.inr (ix j)))

def satAtSix : (Lang S).BoundedFormula Empty 6 :=
  (atom S verifyRel ![2,6]).ex

def terminalAtSix : (Lang S).BoundedFormula Empty 6 :=
  ((atom S (verdictRel true) id) ⊓ satAtSix S) ⊔
  ((atom S (verdictRel false) id) ⊓ (satAtSix S).not)

def totalAtThree : (Lang S).BoundedFormula Empty 3 :=
  (atom S rawRel ![2]).imp ((terminalAtSix S).ex.ex.ex)

def totalAtTwo : (Lang S).BoundedFormula Empty 2 :=
  (atom S validRel ![0]) ⊓ ((atom S posRel ![1]) ⊓ (totalAtThree S).all)

def TotalSentence : (Lang S).Sentence := (totalAtTwo S).ex.ex

theorem atom_realize {M : Type} [(Lang S).Structure M] {k n : Nat}
    (r : (Fin k→Val)→Prop) (ix : Fin k→Fin n) (v : Empty→M) (x : Fin n→M) :
    (atom S r ix).Realize v x ↔ RelMap (L:=Lang S) r (fun j=>x (ix j)) := by
  rfl

/-- Semantics on an arbitrary first-order structure of this language,
not particular to the ultrapower. -/
def TotalSem {M : Type} [(Lang S).Structure M] : Prop :=
  ∃ A d : M, RelMap (L:=Lang S) validRel ![A] ∧ RelMap (L:=Lang S) posRel ![d] ∧
    ∀ F : M,RelMap (L:=Lang S) rawRel ![F] →
      ∃ t z w : M,
        (RelMap (L:=Lang S) (verdictRel true) ![A,d,F,t,z,w] ∧
          ∃ a,RelMap (L:=Lang S) verifyRel ![F,a]) ∨
        (RelMap (L:=Lang S) (verdictRel false) ![A,d,F,t,z,w] ∧
          ¬∃ a,RelMap (L:=Lang S) verifyRel ![F,a])

theorem sentence_semantics {M : Type} [(Lang S).Structure M] :
    M ⊨ TotalSentence S ↔ TotalSem (M:=M) S := by
  change BoundedFormula.Realize (TotalSentence S) (fun j=>Empty.elim j) Fin.elim0 ↔ _
  simp only [TotalSentence,totalAtTwo,totalAtThree,terminalAtSix,satAtSix,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_inf,BoundedFormula.realize_sup,BoundedFormula.realize_imp,
    BoundedFormula.realize_not,atom_realize]
  unfold TotalSem
  -- Quantified environments built by snoc are exactly the displayed
  -- ordered tuples at the indices used by each native relation.
  apply exists_congr
  intro A
  apply exists_congr
  intro d
  let x2:=Fin.snoc (α := fun _=>M) (Fin.snoc (α := fun _=>M) (Fin.elim0 : Fin 0→M) A) d
  have ha:(fun j=>x2 (![0] j))=(![A]:Fin 1→M):=by funext j; fin_cases j; rfl
  have hd:(fun j=>x2 (![1] j))=(![d]:Fin 1→M):=by funext j; fin_cases j; rfl
  change (RelMap (L:=Lang S) validRel (fun j=>x2 (![0] j)) ∧ _) ↔ _
  rw [ha]
  apply and_congr_right
  intro _
  change (RelMap (L:=Lang S) posRel (fun j=>x2 (![1] j)) ∧ _) ↔ _
  rw [hd]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro F
  let x3:=Fin.snoc (α := fun _=>M) x2 F
  have hf:(fun j=>x3 (![2] j))=(![F]:Fin 1→M):=by funext j; fin_cases j; rfl
  change (RelMap (L:=Lang S) rawRel (fun j=>x3 (![2] j)) → _) ↔ _
  rw [hf]
  apply imp_congr_right
  intro _
  apply exists_congr
  intro t
  apply exists_congr
  intro z
  apply exists_congr
  intro w
  let x6:=Fin.snoc (α := fun _=>M) (Fin.snoc (α := fun _=>M) (Fin.snoc (α := fun _=>M) x3 t) z) w
  have hv:(fun j=>x6 (id j))=(![A,d,F,t,z,w]:Fin 6→M):=by funext j; fin_cases j <;> rfl
  have hs (a : M):(fun j=>Fin.snoc (α := fun _=>M) x6 a (![2,6] j))=(![F,a]:Fin 2→M):=by funext j; fin_cases j <;> rfl
  change ((RelMap (L:=Lang S) (verdictRel true) (fun j=>x6 (id j)) ∧
    ∃ a,RelMap (L:=Lang S) verifyRel (fun j=>Fin.snoc (α := fun _=>M) x6 a (![2,6] j))) ∨
    (RelMap (L:=Lang S) (verdictRel false) (fun j=>x6 (id j)) ∧
    ¬∃ a,RelMap (L:=Lang S) verifyRel (fun j=>Fin.snoc (α := fun _=>M) x6 a (![2,6] j)))) ↔ _
  simp_rw [hv,hs]

theorem total_hull_sentence (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g)
    (h:HullTotal U g) : Hull S U g cl ⊨ TotalSentence S := by
  apply (sentence_semantics S).mpr
  exact actual_model_total S U g cl h

theorem source_hull_sentence (P : Problem) (cc : CanonicalClosure P)
    (cl : OpClosed S P.U P.g) :
    Hull S P.U P.g cl ⊨ UT S ∧ Hull S P.U P.g cl ⊨ TotalSentence S :=
  ⟨hull_models_UT S P.U P.g cl,total_hull_sentence S P.U P.g cl (saturated_total P cc)⟩

/-- No proof-soundness theorem or arithmetic endpoint identification is
used here. A model of this true universal theory and its concrete
sentence rules out semantic entailment of the literal negation. -/
theorem universal_not_entails_neg (P : Problem) (cc : CanonicalClosure P)
    (cl : OpClosed S P.U P.g) :
    ¬(∀ (M : Type) [(Lang S).Structure M] [Nonempty M],
      M ⊨ UT S → M ⊨ (TotalSentence S).not) := by
  intro h
  have ht:=source_hull_sentence S P cc cl
  have hn:=h (Hull S P.U P.g cl) ht.1
  change ¬(Hull S P.U P.g cl ⊨ TotalSentence S) at hn
  exact hn ht.2

#print axioms atom_realize
#print axioms sentence_semantics
#print axioms total_hull_sentence
#print axioms source_hull_sentence
#print axioms universal_not_entails_neg
end
end ATG.PaperII.ActualTotalSentence
