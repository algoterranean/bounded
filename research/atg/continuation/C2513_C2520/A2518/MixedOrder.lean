import Lean
namespace ATG.MixedOrder2518

/-- Explicit modular linear combination of actual kept prefix restrictions. -/
def lcomb (M : Nat) (F : List Bool → Nat) (t : List Bool) :
    List (Nat × List Bool) → Nat
  | [] => 0
  | (a,p)::xs => (a * F (p ++ t) + lcomb M F t xs) % M

theorem lcomb_zero (M : Nat) (F : List Bool → Nat) (t : List Bool)
    (xs : List (Nat × List Bool))
    (h : ∀ ap ∈ xs, F (ap.2++t)=0) :
    lcomb M F t xs=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | mk c p =>
      have h1 := h (c,p) (by simp)
      have h2 : ∀ ap ∈ xs,F (ap.2++t)=0 := by
        intro ap hm
        exact h ap (List.mem_cons_of_mem _ hm)
      simp [lcomb,h1,ih h2]

/-- If recursively verified dependencies of a sum hold on each actual
kept prefix, and every final kept value is zero, the entire Boolean
function is zero. This is backward induction on the remaining word. -/
theorem dependency_zero (F : List Bool → Nat) (M L : Nat)
    (K : Nat → List (List Bool))
    (C : Nat → List Bool → Bool → List (Nat × List Bool))
    (initial : [] ∈ K 0)
    (supports : ∀ j p b ap, ap ∈ C j p b → ap.2 ∈ K (j+1))
    (relation : ∀ j p b t, p∈K j → j+1+t.length=L →
      F (p++b::t)=lcomb M F t (C j p b))
    (final : ∀ p ∈ K L,F p=0) :
    ∀ w : List Bool,w.length=L → F w=0 := by
  have all : ∀ t : List Bool,∀ j, j+t.length=L →
      ∀ p∈K j,F (p++t)=0 := by
    intro t
    induction t with
    | nil =>
      intro j hj p hp
      simp at hj
      subst j
      simpa using final p hp
    | cons b t ih =>
      intro j hj p hp
      have hlen : j+1+t.length=L := by
        simp only [List.length_cons] at hj
        omega
      rw [relation j p b t hp hlen]
      apply lcomb_zero
      intro ap hm
      exact ih (j+1) hlen ap.2 (supports j p b ap hm)
  intro w hw
  simpa using all w 0 (by simpa using hw) [] initial

/-- Boolean nonzero search by exact zero tests on the two branches. -/
theorem nonzero_branch (F : List Bool → Nat) (p : List Bool)
    (t : List Bool) (n : Nat)
    (h : t.length=n+1) (hn : F (p++t)≠0) :
    ∃ b : Bool,∃ v : List Bool,v.length=n ∧ F (p++b::v)≠0 := by
  cases t with
  | nil => simp at h
  | cons b v =>
    exact ⟨b,v,by simpa using h,hn⟩

/-- Independently proved sound support carries the extracted nonzero
word to an actual witness, without claiming ambient completeness. -/
theorem extract_sound {W : Type} (B : W → Nat) (Val : W → Prop)
    (sound : ∀ w,B w≠0 → Val w) (w : W) (hn : B w≠0) : Val w :=
  sound w hn

#print axioms lcomb_zero
#print axioms dependency_zero
#print axioms nonzero_branch
#print axioms extract_sound
end ATG.MixedOrder2518
