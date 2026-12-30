import PaperII
import FiniteRosterRecovered
/- Recreated after scratch loss from retained context; not original bytes or fresh replay. -/
namespace ATG.PAResearch.Recovery
open ATG.PaperII

def unitClause : List Literal := [⟨0,true⟩]

theorem unitBlock_exact : unitBlock = encodeClause unitClause := by decide

theorem repeat_raw_exact (n : Nat) :
    repeatedUnit n = encodeCNF (List.replicate n unitClause) := by
  simp [repeatedUnit, encodeCNF, List.map_replicate, unitBlock_exact]

theorem repeat_legal_actual (n : Nat) :
    RawParser.parse (repeatedUnit n) = some (List.replicate n unitClause) := by
  rw [repeat_raw_exact, RawParser.parse_complete]

theorem unitWidth : clauseWidth unitClause=1 := by decide

theorem repeat_width_aux (n : Nat) (k : Nat) :
    (List.replicate n unitClause).foldl (fun m c => max m (clauseWidth c)) k =
      if n=0 then k else max k 1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, ih, unitWidth]

theorem repeat_semantic_actual (n : Nat) (hn : 0<n) :
    semanticVerify (List.replicate n unitClause) [true] = true := by
  have hwidth : formulaWidth (List.replicate n unitClause)=1 := by
    simp [formulaWidth, repeat_width_aux, Nat.ne_of_gt hn]
  unfold semanticVerify
  rw [hwidth]
  simp [List.all_replicate, unitClause, litTrue]

theorem repeat_verifies_actual (n : Nat) (hn : 0<n) :
    RawParser.verify (repeatedUnit n) [true,true]=true := by
  simp [RawParser.verify, repeat_legal_actual, RawParser.stripMarker,
    repeat_semantic_actual n hn]

theorem actual_raw_defeat (rosters : Nat → List Word)
    (yes : Nat → Nat → Word → Bool)
    (matchReq : ∀ m d w, yes m d w=true → w ∈ rosters m) :
    ∀ m, ∃ w, RawParser.verify w [true,true]=true ∧
      ∀ d, yes m d w=false := by
  intro m
  refine ⟨defeatingQuery (rosters m),repeat_verifies_actual _ (by omega),?_⟩
  intro d
  cases h : yes m d (defeatingQuery (rosters m)) with
  | false => rfl
  | true => exact False.elim (defeating_not_present _ (matchReq _ _ _ h))

#print axioms repeat_raw_exact
#print axioms repeat_legal_actual
#print axioms repeat_verifies_actual
#print axioms actual_raw_defeat
end ATG.PAResearch.Recovery
