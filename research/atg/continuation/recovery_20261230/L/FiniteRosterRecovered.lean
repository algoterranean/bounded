import Std
/- Recreated after scratch loss from retained context; not original bytes or fresh replay. -/
namespace ATG.PAResearch.Recovery
abbrev Word := List Bool

def unitBlock : Word :=
  [false,false,false, false,true,false, true,false,false,
   true,false,true, false,false,true]

def repeatedUnit (n : Nat) : Word :=
  (List.replicate n unitBlock).flatten ++ [true]

def physicalUnitParser : Word → Bool
  | [true] => true
  | false::false::false::false::true::false::true::false::false::
      true::false::true::false::false::true::tail =>
      physicalUnitParser tail
  | _ => false

theorem repeat_parse (n : Nat) : physicalUnitParser (repeatedUnit n) = true := by
  induction n with
  | zero => decide
  | succ n ih =>
    simpa [repeatedUnit, List.replicate_succ, unitBlock, physicalUnitParser,
      List.flatten_cons, List.append_assoc] using ih

theorem repeat_length (n : Nat) : (repeatedUnit n).length = 15*n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [repeatedUnit, List.replicate_succ, unitBlock] at *
    omega

def maxRaw : List Word → Nat
  | [] => 0
  | r::rs => max r.length (maxRaw rs)

theorem length_le_maxRaw (w : Word) (rs : List Word) (h : w ∈ rs) :
    w.length ≤ maxRaw rs := by
  induction rs with
  | nil => simp at h
  | cons r rs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def defeatingQuery (rs : List Word) : Word := repeatedUnit (maxRaw rs+1)

theorem defeating_not_present (rs : List Word) :
    defeatingQuery rs ∉ rs := by
  intro h
  have hh := length_le_maxRaw _ _ h
  simp [defeatingQuery, repeat_length] at hh
  omega

theorem defeating_legal_fragment (rs : List Word) :
    physicalUnitParser (defeatingQuery rs)=true := repeat_parse _

def fragmentSat (n : Nat) (b : Bool) : Bool :=
  (List.replicate n b).all id

theorem repeatedUnit_true (n : Nat) : fragmentSat n true=true := by
  induction n with
  | zero => decide
  | succ n ih => simpa [fragmentSat, List.replicate_succ] using ih

theorem same_controller_obstruction (rosters : Nat → List Word)
    (yes : Nat → Nat → Word → Bool)
    (matchReq : ∀ m d w, yes m d w=true → w ∈ rosters m) :
    ∀ m, ∃ w, physicalUnitParser w=true ∧
      (∃ n, w=repeatedUnit n ∧ fragmentSat n true=true) ∧
      ∀ d, yes m d w=false := by
  intro m
  refine ⟨defeatingQuery (rosters m), defeating_legal_fragment _,
    ⟨maxRaw (rosters m)+1,rfl,repeatedUnit_true _⟩,?_⟩
  intro d
  cases h : yes m d (defeatingQuery (rosters m)) with
  | false => rfl
  | true => exact False.elim (defeating_not_present _ (matchReq _ _ _ h))

theorem history_no_violation {α β : Type}
    (P : α → Prop) (check : β → Bool)
    (complete : ∀ a, ¬P a → ∃ h, check h=true)
    (universal : ∀ h, check h=false) : ∀ a, P a := by
  intro a
  apply Classical.byContradiction
  intro ha
  obtain ⟨h,hh⟩ := complete a ha
  rw [universal h] at hh
  contradiction

#print axioms repeat_parse
#print axioms repeat_length
#print axioms defeating_not_present
#print axioms defeating_legal_fragment
#print axioms repeatedUnit_true
#print axioms same_controller_obstruction
#print axioms history_no_violation
end ATG.PAResearch.Recovery
