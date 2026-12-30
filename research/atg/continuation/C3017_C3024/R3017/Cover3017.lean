import Std
namespace R3017
variable {A W : Type} (V : A→W→Prop)
def genuine (V : A→W→Prop) (a : A) (ws : List W) : Prop :=
    (∀ w∈ws,V a w) ∧ (∀ w,V a w→w∈ws)

-- A checked cover proof need not partition: overlaps are allowed.
theorem union_cover (a : A) (classes : List (W→Prop))
    (menus : (W→Prop)→List W)
    (cover : ∀ w,V a w→∃ C∈classes,C w)
    (localProof : ∀ C∈classes,genuine (fun a w => V a w ∧ C w) a (menus C)) :
    genuine V a (classes.flatMap menus) := by
  constructor
  · intro w hw
    obtain ⟨C,hC,hwC⟩ := List.mem_flatMap.mp hw
    exact ((localProof C hC).1 w hwC).1
  · intro w hw
    obtain ⟨C,hC,hCW⟩ := cover w hw
    exact List.mem_flatMap.mpr ⟨C,hC,(localProof C hC).2 w ⟨hw,hCW⟩⟩

theorem size_bound (classes : List (W→Prop)) (menus : (W→Prop)→List W)
    (K : Nat) (h : ∀ C∈classes,(menus C).length≤K) :
    (classes.flatMap menus).length ≤ classes.length*K := by
  induction classes with
  | nil => simp
  | cons C cs ih =>
    have h1 := h C (by simp)
    have h2 := ih (fun C' hc => h C' (by simp [hc]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    omega

theorem unique_branch (a : A) (C : W→Prop) (candidate : Option W)
    (sound : ∀ w,candidate=some w→V a w∧C w)
    (complete : ∀ w,V a w→C w→candidate=some w) :
    genuine (fun a w=>V a w∧C w) a candidate.toList := by
  constructor
  · intro w hw
    cases he : candidate with
    | none => simp [he] at hw
    | some y =>
      simp [he] at hw
      exact sound w (by simpa [hw] using he)
  · intro w hw
    rw [complete w hw.1 hw.2]; simp

#print axioms union_cover
#print axioms size_bound
#print axioms unique_branch
end R3017
