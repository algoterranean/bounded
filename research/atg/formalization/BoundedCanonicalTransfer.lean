import CanonicalStrings

/-! Transfer of a genuine standard total canonical-string relation with
a specified term bound to the actual polynomial cut. Formula p has
the output as its innermost free string parameter (index 0). -/
namespace ATG.BoundedCanonicalTransfer
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.TwoSorted Filter
noncomputable section

def StandardWitness (p : Formula) (b : NTerm) : Prop :=
  ∀ (n : NEnv stdModel) (s : SEnv stdModel), (∀ j, Canon (s j)) →
    ∃ t : List Bool, Canon t ∧ t.length ≤ evalTerm stdModel n s b ∧
      Eval stdModel n (push t s) p

def CutWitness (p : Formula) (b : NTerm) : Prop :=
  ∀ (n : NEnv canonicalCut) (s : SEnv canonicalCut),
    ∃ t : canonicalCut.Str, canonicalCut.le (canonicalCut.length t) (evalTerm canonicalCut n s b) ∧
      Eval canonicalCut n (push t s) p

theorem stringRep_push (w : Nat → List Bool) (s : SR) :
    Srep (push w s) = push (ofStrings w) (Srep s) := by
  funext j
  cases j <;> rfl

theorem stringAt_push (w : Nat → List Bool) (s : SR) (i : Nat) :
    strAt (push w s) i = push (w i) (strAt s i) := by
  funext j
  cases j <;> rfl

/-- Simultaneously use canonical representatives, not an unjustified
countable intersection of individual ultrafilter-large canonicality sets. -/
theorem canonical_reps (s : SEnv canonicalCut) :
    ∃ r : SR, Srep r = canonicalInclusion.sImage s ∧ ∀ j i, Canon (r j i) := by
  classical
  have hs : ∀ (a : S), ∃ g : Nat → List Bool, ofStrings g = a :=
    fun a => Quotient.exists_rep a
  let r : SR := fun j => Classical.choose (hs (s j).val)
  have hr : ∀ j, ofStrings (r j) = (s j).val :=
    fun j => Classical.choose_spec (hs (s j).val)
  refine ⟨fun j i => trim (r j i), ?_, fun j i => trim_canon (r j i)⟩
  funext j
  change trimS (ofStrings (r j)) = (s j).val
  rw [hr j]
  exact (s j).property.1

/-- Every genuine standard bounded-output instance for this matrix yields
a genuine cut witness with that bound. The term b uses only old parameters. -/
theorem bounded_witness_transfer (p : Formula) (b : NTerm)
    (h : StandardWitness p b) : CutWitness p b := by
  classical
  intro n s
  let nr : NR := fun j => Classical.choose (exists_seq (n j).val)
  have hn : Nrep nr = canonicalInclusion.nImage n :=
    funext fun j => Classical.choose_spec (exists_seq (n j).val)
  obtain ⟨sr,hs,hcanon⟩ := canonical_reps s
  have hw : ∀ i, ∃ t : List Bool, Canon t ∧
      t.length ≤ evalTerm stdModel (natAt nr i) (strAt sr i) b ∧
      Eval stdModel (natAt nr i) (push t (strAt sr i)) p :=
    fun i => h (natAt nr i) (strAt sr i) (fun j => hcanon j i)
  let w : Nat → List Bool := fun i => Classical.choose (hw i)
  have hw' : ∀ i, Canon (w i) ∧
      (w i).length ≤ evalTerm stdModel (natAt nr i) (strAt sr i) b ∧
      Eval stdModel (natAt nr i) (push (w i) (strAt sr i)) p :=
    fun i => Classical.choose_spec (hw i)
  have hbound : leM (Len (ofStrings w)) (evalTerm ambient (Nrep nr) (Srep sr) b) := by
    rw [eval_term_seq]
    exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i => (hw' i).2.1)
  rw [hn,hs,← canonicalInclusion.term_preservation b n s] at hbound
  have hp : Poly (Len (ofStrings w)) :=
    poly_initial (evalTerm canonicalCut n s b).property hbound
  let t : canonicalCut.Str :=
    ⟨ofStrings w,(canonS_rep _).mpr (Filter.Eventually.of_forall fun i => (hw' i).1),hp⟩
  refine ⟨t,hbound,?_⟩
  apply (canonical_absoluteness p n (push t s)).mpr
  have he := (bounded_los p nr (push w sr)).mpr
    (Filter.Eventually.of_forall fun i => by rw [stringAt_push]; exact (hw' i).2.2)
  rw [stringRep_push,hn,hs] at he
  have hpush : canonicalInclusion.sImage (push t s) =
      push (ofStrings w) (canonicalInclusion.sImage s) := by
    funext j
    cases j <;> rfl
  rw [hpush]
  exact he

#print axioms stringRep_push
#print axioms stringAt_push
#print axioms canonical_reps
#print axioms bounded_witness_transfer
end
end ATG.BoundedCanonicalTransfer
