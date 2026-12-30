import Std
namespace ATG.Projection3090

-- Exact marked branch shape after physical first-terminal/clock validation.
def Q (physical sign yesValid challengeValid : Bool) : Bool :=
  physical && (if sign then yesValid else !challengeValid)

theorem yes_witness_ignored (a b : Bool) :
    Q true true true a = Q true true true b := rfl

theorem no_failure_genuine (challenge : Bool)
    (hf : Q true false false challenge = false) : challenge = true := by
  cases challenge <;> simp [Q] at *

theorem no_one_bit (a b : Bool) (h : a=b) :
    Q true false false a = Q true false false b := by rw [h]

-- A candidate record is produced by actual physical run independently
-- of submitted challenge; this is not an assertion that Q passes.
def candidates {E F W Z : Type}
    (R : E → F → Z) (e : E) :
    List (E → List Z → F × W) → List Z → List Z
 | [], _ => []
 | t::ts, past =>
   let z := R e (t e past).1
   z :: candidates R e ts (past ++ [z])

-- Agreement is only needed on the actually traversed candidate prefix.
def agreePrefix {E F W Z : Type} (R : E → F → Z) (old new : E) :
    List (E → List Z → F × W) → List Z → Prop
 | [], _ => True
 | t::ts, past =>
   (t old past).1 = (t new past).1 ∧
   R old (t old past).1 = R new (t new past).1 ∧
   agreePrefix R old new ts (past ++ [R old (t old past).1])

theorem candidate_replay {E F W Z : Type} (R : E → F → Z)
    (old new : E) (ts : List (E → List Z → F × W)) (past : List Z)
    (h : agreePrefix R old new ts past) :
    candidates R old ts past = candidates R new ts past := by
  induction ts generalizing past with
  | nil => rfl
  | cons t ts ih =>
    rcases h with ⟨_,hr,ht⟩
    unfold candidates
    rw [←hr]
    exact congrArg (List.cons (R old (t old past).1)) (ih _ ht)

theorem projected_term_replay {E F W Z : Type} (R : E → F → Z)
    (e : E) (terms terms' : List (E → List Z → F × W))
    (h : ∀ z, terms.map (fun f => (f e z).1) =
               terms'.map (fun f => (f e z).1))
    (past : List Z) : candidates R e terms past = candidates R e terms' past := by
  induction terms generalizing terms' past with
  | nil =>
    specialize h past
    cases terms' with
    | nil => rfl
    | cons t ts => simp at h
  | cons t ts ih =>
    cases terms' with
    | nil => specialize h past; simp at h
    | cons t' ts' =>
      have hh : (t e past).1 = (t' e past).1 := by
        exact (List.cons.inj (h past)).1
      have ht : ∀ z, ts.map (fun f => (f e z).1) =
                           ts'.map (fun f => (f e z).1) := by
        intro z
        exact (List.cons.inj (h z)).2
      unfold candidates
      rw [←hh]
      exact congrArg (List.cons (R e (t e past).1)) (ih ts' ht _)

-- If one complete attempt still contains failed Q, its earliest false-NO
-- can always supply the witness to retain even when later W outputs differ.
theorem failed_row_has_witness (s v : Bool)
    (h : Q true s true v = false) : s = false ∧ v = true := by
  cases s <;> cases v <;> simp [Q] at *

#print axioms yes_witness_ignored
#print axioms no_failure_genuine
#print axioms no_one_bit
#print axioms candidate_replay
#print axioms projected_term_replay
#print axioms failed_row_has_witness
end ATG.Projection3090
