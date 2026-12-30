import Std
namespace R2769

/-- Planted actual relation; the witness is derived from seed, and any verified
    output projects to a preimage of exactly the queried target. -/
theorem solve_all_inverts {X Y Formula W Code : Type}
    (f : X→Y) (F : Y→Formula) (val : Formula→W→Bool)
    (plant : X→W) (extract : W→X) (search : Code→Formula→W)
    (hplant : ∀ x, val (F (f x)) (plant x)=true)
    (hproj : ∀ y w, val (F y) w=true → f (extract w)=y)
    (e : Code)
    (all : ∀ x, val (F (f x)) (search e (F (f x)))=true) :
    ∀ x, f (extract (search e (F (f x))))=f x := by
  intro x
  exact hproj (f x) _ (all x)

/-- Any actual failing inversion is a witnessed native search failure, assuming
    exact compiler projection and planted assignment. -/
theorem inversion_failure_refutes {X Y Formula W Code : Type}
    (f : X→Y) (F : Y→Formula) (val : Formula→W→Bool)
    (plant : X→W) (extract : W→X) (search : Code→Formula→W)
    (hplant : ∀ x, val (F (f x)) (plant x)=true)
    (hproj : ∀ y w, val (F y) w=true → f (extract w)=y)
    (e : Code) (x : X)
    (hbad : f (extract (search e (F (f x))))≠f x) :
    val (F (f x)) (plant x)=true ∧ val (F (f x)) (search e (F (f x)))=false := by
  refine ⟨hplant x,?_⟩
  cases hh : val (F (f x)) (search e (F (f x))) with
  | false => rfl
  | true => exact False.elim (hbad (hproj (f x) _ hh))

def selectFailure {X : Type} (ok : X→Bool) : List X→Option X
  | [] => none
  | x::xs => if ok x then selectFailure ok xs else some x

theorem select_sound {X : Type} (ok : X→Bool) (xs : List X) (x : X) :
    selectFailure ok xs = some x → x∈xs ∧ ok x=false := by
  induction xs with
  | nil => simp [selectFailure]
  | cons y ys ih =>
    intro h
    simp only [selectFailure] at h
    split at h
    · obtain ⟨hm,hf⟩ := ih h
      simp [hm,hf]
    · rename_i hy
      cases h
      simp_all

theorem select_complete {X : Type} (ok : X→Bool) (xs : List X) :
    (∃ x∈xs, ok x=false) → ∃ x, selectFailure ok xs=some x := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rintro ⟨x,hx,hf⟩
    unfold selectFailure
    split
    · rename_i hy
      rcases List.mem_cons.mp hx with h | h
      · subst x; simp_all
      · exact ih ⟨x,h,hf⟩
    · exact ⟨y,rfl⟩

#print axioms solve_all_inverts
#print axioms inversion_failure_refutes
#print axioms select_sound
#print axioms select_complete
end R2769
