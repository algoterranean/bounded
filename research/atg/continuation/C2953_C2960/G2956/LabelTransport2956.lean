import Std
namespace ATG.LabelTransport2956

-- The label is the actual observed interface of a valid native witness.
-- Retain a selected genuine representative of each marked label, not every
-- witness. Map proofs must preserve the stated label transition.
theorem compatible_pick {W L : Type}
    (A B C : W → Prop) (la lb lc : W → L)
    (a b : L) (compat : L → L → Prop) (out : L → L → L)
    (join : W → W → W) (u v : W)
    (hu : A u) (hv : B v) (ha : la u = a) (hb : lb v = b)
    (hc : compat a b)
    (sound : ∀ x y, A x → B y → compat (la x) (lb y) →
        C (join x y) ∧ lc (join x y) = out (la x) (lb y)) :
    C (join u v) ∧ lc (join u v) = out a b := by
  have h : compat (la u) (lb v) := by rw [ha,hb]; exact hc
  obtain ⟨h1,h2⟩ := sound u v hu hv h
  exact ⟨h1,by rw [h2,ha,hb]⟩

inductive Recipe {K L : Type}
   (root mark : K → L → Prop)
   (edge : K → L → K → L → Prop)
   (join : K → L → K → L → K → L → Prop) : K → L → Prop
| seed {i a} : root i a → Recipe root mark edge join i a
| teacher {i a} : mark i a → Recipe root mark edge join i a
| unary {i a j b} : edge i a j b → Recipe root mark edge join i a →
    Recipe root mark edge join j b
| product {i a j b k c} : join i a j b k c →
    Recipe root mark edge join i a → Recipe root mark edge join j b →
    Recipe root mark edge join k c

theorem provenance_marked {K L : Type}
    (root mark : K → L → Prop)
    (edge : K → L → K → L → Prop)
    (join : K → L → K → L → K → L → Prop)
    (hr : ∀ i a, root i a → mark i a)
    (he : ∀ i a j b, edge i a j b → mark i a → mark j b)
    (hj : ∀ i a j b k c, join i a j b k c → mark i a → mark j b → mark k c)
    {k c} (h : Recipe root mark edge join k c) : mark k c := by
  induction h with
  | seed h => exact hr _ _ h
  | teacher h => exact h
  | unary h _ ih => exact he _ _ _ _ h ih
  | product h _ _ ih1 ih2 => exact hj _ _ _ _ _ _ h ih1 ih2

theorem no_key_rejects {K L W : Type}
    (mark : K → L → Prop) (Val : K → W → Prop) (label : K → W → L)
    (k : K) (w : W) (none : ∀ l, ¬ mark k l)
    (prov : Val k w → mark k (label k w)) :
    ¬ Val k w := fun h => none _ (prov h)

-- Key markedness is existential in labels. A witness chosen at one marked
-- label supplies a genuine YES independent of the current challenge.
theorem yes_key_valid {K L W : Type}
    (mark : K → L → Prop) (Val : K → W → Prop) (pick : K → L → W)
    (sound : ∀ k l, mark k l → Val k (pick k l))
    (k : K) (h : ∃ l, mark k l) : ∃ w, Val k w := by
  obtain ⟨l,hl⟩ := h
  exact ⟨pick k l,sound k l hl⟩

#print axioms compatible_pick
#print axioms provenance_marked
#print axioms no_key_rejects
#print axioms yes_key_valid
end ATG.LabelTransport2956
