import Std
namespace Root2375

theorem finiteSubstitute {X A W : Type} (a : X → A) (t : X → A → W)
    (bad : X → W → Prop) (x : X)
    (oldSafe : ∀ w, ¬ bad x w) : ¬bad x (t x (a x)) :=
  oldSafe _

theorem subsetLen {A : Type} [DecidableEq A] (pool bad : List A)
    (nd : pool.Nodup) (sub : pool ⊆ bad) : pool.length ≤ bad.length := by
  induction pool generalizing bad with
  | nil => simp
  | cons a l ih =>
    have am : a ∈ bad := sub (by simp)
    have ndd := List.nodup_cons.mp nd
    have ss : l ⊆ bad.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => ndd.1 (e ▸ hb)
      apply (List.mem_erase_of_ne ne).2
      exact sub (by simp [hb])
    have hh := ih (bad.erase a) ndd.2 ss
    have he := List.length_erase_of_mem am
    have hp : 0 < bad.length := List.length_pos_of_mem am
    simp only [List.length_cons]
    omega

theorem finiteListAvoidance {A : Type} [DecidableEq A] (pool bad : List A)
    (h : pool.length > bad.length) (nd : pool.Nodup) :
    ∃ a, a ∈ pool ∧ a ∉ bad := by
  apply Classical.byContradiction
  intro contra
  have sub : pool ⊆ bad := by
    intro a ha
    apply Classical.byContradiction
    intro hb
    exact contra ⟨a,ha,hb⟩
  have hc := subsetLen pool bad nd sub
  omega

theorem probesAllFail {W : Type} (L : List W) (V : W → Bool)
    (h : L.find? V = none) : ∀ w ∈ L, V w = false := by
  intro w hw
  have hall := List.find?_eq_none.mp h
  have hh := hall w hw
  cases e : V w <;> simp_all

theorem probesYesSound {W : Type} (L : List W) (V : W → Bool)
    (w : W) (h : L.find? V = some w) : V w = true :=
  List.find?_some h

theorem sharedRawWitness {F W : Type} (V : F → W → Bool)
    (f g : F) (w : W) (same : f=g) (h : V f w=true) : V g w=true := by
  simpa [same] using h

theorem matrixFromFixedRecord {F W Z : Type} (Q : F → W → Z → Prop)
    (r : F → Z) (h : ∀ f w, Q f w (r f)) : ∀ f w, ∃ z, Q f w z :=
  fun f w => ⟨r f,h f w⟩

#print axioms finiteSubstitute
#print axioms subsetLen
#print axioms finiteListAvoidance
#print axioms probesAllFail
#print axioms probesYesSound
#print axioms sharedRawWitness
#print axioms matrixFromFixedRecord
end Root2375
