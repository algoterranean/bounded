import Std
namespace ATG.OracleElim2986

-- A bounded Boolean-query decision tree. A leaf contains the entire
-- ordinary challenge (including the actual submitted witness).
inductive Tree (X : Type) where
  | leaf : X → Tree X
  | ask : Tree X → Tree X → Tree X

def leaves : Tree X → List X
  | .leaf x => [x]
  | .ask l r => leaves l ++ leaves r

def follow : Tree X → List Bool → X
  | .leaf x, _ => x
  | .ask l _, [] => follow l []
  | .ask l _, false::xs => follow l xs
  | .ask _ r, true::xs => follow r xs

theorem actual_leaf_mem (t : Tree X) (oracle : List Bool) :
    follow t oracle ∈ leaves t := by
  induction t generalizing oracle with
  | leaf x => simp [follow,leaves]
  | ask l r hl hr =>
    cases oracle with
    | nil => exact List.mem_append_left _ (hl [])
    | cons b rest =>
      cases b
      · exact List.mem_append_left _ (hl rest)
      · exact List.mem_append_right _ (hr rest)

theorem all_actual (t : Tree X) (oracle : List Bool)
    (Q : X → Z → Prop) (reply : X → Z)
    (good : ∀ x ∈ leaves t, Q x (reply x)) :
    Q (follow t oracle) (reply (follow t oracle)) :=
  good _ (actual_leaf_mem t oracle)

-- If every branch in every replay has a good response, the real oracle
-- branch does too; its second move must use its actual first response.
theorem two_round_branch (first : Tree X) (next : X → Z → Tree X)
    (a b : List Bool) (Q : X → Z → Prop) (reply : X → Z)
    (h1 : ∀ x ∈ leaves first, Q x (reply x))
    (h2 : ∀ x ∈ leaves first, ∀ y ∈ leaves (next x (reply x)), Q y (reply y)) :
    Q (follow first a) (reply (follow first a)) ∧
    Q (follow (next (follow first a) (reply (follow first a))) b)
       (reply (follow (next (follow first a) (reply (follow first a))) b)) :=
  ⟨all_actual first a Q reply h1,
   all_actual _ b Q reply (h2 _ (actual_leaf_mem first a))⟩

-- A graph-checked finite candidate menu selects the exact unique
-- output; unlike a Boolean bit oracle, it reconstructs the whole word.
theorem candidate_unique (G : X → Z → Prop) (f : X → Z)
    (hf : ∀ x, G x (f x))
    (single : ∀ x y z, G x y → G x z → y=z)
    (M : X → List Z) (cover : ∀ x, ∃ z ∈ M x, G x z) :
    ∀ x, f x ∈ M x := by
  intro x
  obtain ⟨z,hz,hg⟩ := cover x
  rw [single x (f x) z (hf x) hg]
  exact hz

theorem finite_range_closed (f : X → Z) (closed : Z → Prop)
    (R : List Z) (range : ∀ x, f x ∈ R)
    (keep : ∀ z ∈ R, closed z) : ∀ x, closed (f x) :=
  fun x => keep _ (range x)

#print axioms actual_leaf_mem
#print axioms all_actual
#print axioms two_round_branch
#print axioms candidate_unique
#print axioms finite_range_closed
end ATG.OracleElim2986
