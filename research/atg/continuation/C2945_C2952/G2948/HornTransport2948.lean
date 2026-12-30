import Std
namespace ATG.HornTransport2948

-- Provenance of *valid* candidate outputs. A map is used only after actual
-- validity checks (a failed check can output a known invalid dummy).
-- Teacher leaves refer only to previously selected genuine YES.
inductive Recipe {K W : Type}
    (seed : K → W → Prop) (mark : K → Prop)
    (edge : K → K → (W → W) → Prop)
    (join : K → K → K → (W → W → W) → Prop) : K → W → Prop
| root {k w} : seed k w → Recipe seed mark edge join k w
| teacher {k w} : mark k → Recipe seed mark edge join k w
| step {i j w f} : edge i j f → Recipe seed mark edge join i w →
    Recipe seed mark edge join j (f w)
| product {i j k u v f} : join i j k f →
    Recipe seed mark edge join i u → Recipe seed mark edge join j v →
    Recipe seed mark edge join k (f u v)

theorem closure_contains {K W : Type}
    (seed : K → W → Prop) (mark : K → Prop)
    (edge : K → K → (W → W) → Prop)
    (join : K → K → K → (W → W → W) → Prop)
    (root : ∀ k w, seed k w → mark k)
    (closed1 : ∀ i j f, edge i j f → mark i → mark j)
    (closed2 : ∀ i j k f, join i j k f → mark i → mark j → mark k)
    {k w} (h : Recipe seed mark edge join k w) : mark k := by
  induction h with
  | root h => exact root _ _ h
  | teacher h => exact h
  | step hf _ hi => exact closed1 _ _ _ hf hi
  | product hf _ _ hi hj => exact closed2 _ _ _ _ hf hi hj

-- Logical core of exact packet challenge acceptance; actual history/clock
-- supplied by fixed physical replay separately.
def SignedOK {K W : Type} (Val : K → W → Prop)
    (mark : K → Bool) (picked : K → W) (k : K) (challenge : W) : Prop :=
  if mark k then Val k (picked k) else ¬ Val k challenge

theorem all_challenges {K W : Type}
    (Val : K → W → Prop) (seed : K → W → Prop)
    (mark : K → Bool) (picked : K → W)
    (edge : K → K → (W → W) → Prop)
    (join : K → K → K → (W → W → W) → Prop)
    (valid_pick : ∀ k, mark k = true → Val k (picked k))
    (root : ∀ k w, seed k w → mark k = true)
    (closed1 : ∀ i j f, edge i j f → mark i = true → mark j = true)
    (closed2 : ∀ i j k f, join i j k f → mark i = true → mark j = true → mark k = true)
    (provenance : ∀ k w, Val k w → Recipe seed (fun j => mark j = true) edge join k w)
    (k : K) (challenge : W) : SignedOK Val mark picked k challenge := by
  unfold SignedOK
  split
  · rename_i hm
    exact valid_pick k hm
  · rename_i hm
    intro hv
    exact hm (closure_contains seed (fun j => mark j = true) edge join root closed1 closed2
      (provenance k challenge hv))

-- One fixed pair of representatives suffices for a proof-certified product
-- edge, irrespective of the number of satisfying witness combinations.
theorem product_pick {K W : Type} (Val : K → W → Prop)
    (pick : K → W) (i j k : K) (f : W → W → W)
    (hi : Val i (pick i)) (hj : Val j (pick j))
    (sound : ∀ x y, Val i x → Val j y → Val k (f x y)) :
    Val k (f (pick i) (pick j)) := sound _ _ hi hj

theorem propagated_implies_mark {V W : Type}
    (Val : V → W → Prop) (edge : V → V → (W → W) → Prop)
    (join : V → V → V → (W → W → W) → Prop)
    (seed : V → W → Prop)
    (seedSound : ∀ v w, seed v w → Val v w)
    (edgeSound : ∀ i j f, edge i j f → ∀ w, Val i w → Val j (f w))
    (joinSound : ∀ i j k f, join i j k f → ∀ u v, Val i u → Val j v → Val k (f u v))
    {k w} (h : Recipe seed (fun _ => False) edge join k w) : Val k w := by
  induction h with
  | root hs => exact seedSound _ _ hs
  | teacher hf => contradiction
  | step hf _ hi => exact edgeSound _ _ _ hf _ hi
  | product hf _ _ hi hj => exact joinSound _ _ _ _ hf _ _ hi hj

#print axioms closure_contains
#print axioms all_challenges
#print axioms product_pick
#print axioms propagated_implies_mark
end ATG.HornTransport2948
