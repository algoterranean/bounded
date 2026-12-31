import Std
namespace ATG.OneWay3260

/-- One-way target can be strictly easier: alternate branch is allowed. -/
def target (C s z gateOK : Prop) : Prop :=
  (s → C) ∧ (¬ s → z) ∧ gateOK

theorem source_lift {C z gateOK : Prop} (hC : C) (hG : gateOK) :
    target C True z gateOK := by
  exact ⟨fun _ => hC, fun h => False.elim (h True.intro), hG⟩

theorem strict_alternative {C z gateOK : Prop} (hC : ¬ C)
    (hz : z) (hG : gateOK) :
    target C False z gateOK ∧ ¬ C := by
  exact ⟨⟨False.elim,fun _ => hz,hG⟩,hC⟩

/-- Any one-way positive witness lift into a known negative query forces
    some coordinate to be false. No converse implication is needed. -/
theorem negative_forces_mismatch {I W A : Type}
    (S : List I) (graph : I → W → Prop) (val : A → Prop)
    (lift : (I → W) → A)
    (neg : ∀ a, ¬ val a)
    (sound : ∀ ys, (∀ i ∈ S, graph i (ys i)) → val (lift ys))
    (ys : I → W) :
    ¬ ∀ i ∈ S, graph i (ys i) := by
  intro all
  exact neg (lift ys) (sound ys all)

theorem coordinate_exists {I W A : Type}
    (S : List I) (graph : I → W → Prop) (val : A → Prop)
    (lift : (I → W) → A)
    (neg : ∀ a, ¬ val a)
    (sound : ∀ ys, (∀ i ∈ S, graph i (ys i)) → val (lift ys))
    (ys : I → W) :
    ∃ i ∈ S, ¬ graph i (ys i) := by
  apply Classical.byContradiction
  intro h
  exact negative_forces_mismatch S graph val lift neg sound ys
    (fun i hi => Classical.byContradiction fun hh => h ⟨i,hi,hh⟩)

/-- A lossless full-record decoder is injective on labels over a fixed
    projected witness, regardless of how labels are chosen. -/
theorem label_separation {R P L : Type} (project : R → P)
    (label : R → L) (decode : P → L → R)
    (a b : R) (ha : decode (project a) (label a)=a)
    (hb : decode (project b) (label b)=b)
    (hp : project a=project b) (hr : a≠b) :
    label a≠label b := by
  intro h
  exact hr (by rw [← ha,← hb,hp,h])

def parity : List Bool → Bool
  | [] => false
  | x::xs => Bool.xor x (parity xs)

/-- One coordinate of a binary CP contraction is invariant under
    permutation of the actual term contributions. -/
theorem parity_perm (a b : List Bool) (h : a.Perm b) :
    parity a=parity b := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [parity,ih]
  | swap x y xs =>
      simp only [parity]
      cases x <;> cases y <;> cases parity xs <;> rfl
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

#print axioms source_lift
#print axioms strict_alternative
#print axioms negative_forces_mismatch
#print axioms coordinate_exists
#print axioms label_separation
#print axioms parity_perm
end ATG.OneWay3260
