import Lean
namespace BoundedWitness1138

-- Logical core of the nested Parikh lemma. Yk/Wk are an increasing
-- countable sequence of size bounds. Sat is the countable saturation
-- property for a fixed bounded universal-input domain; model-theoretic
-- existence of a saturated elementary extension is external.
theorem nested_bound {Y F W : Type}
    (Yk : Nat → Y → Prop) (Wk : Nat → W → Prop)
    (B : F → Prop) (R : Y → F → W → Prop)
    (hY : ∀ i j, i≤j → ∀ y, Yk i y → Yk j y)
    (hW : ∀ i j, i≤j → ∀ w, Wk i w → Wk j w)
    (hSat : ∀ y,
      (∀ k, ∃ f, B f ∧ ∀ w, Wk k w → ¬R y f w) →
      ∃ f, B f ∧ ∀ k w, Wk k w → ¬R y f w)
    (hcut : ∃ y, (∃ k, Yk k y) ∧
      ∀ f, B f → ∃ w, (∃ k, Wk k w) ∧ R y f w) :
    ∃ k y, Yk k y ∧ ∀ f, B f → ∃ w, Wk k w ∧ R y f w := by
  classical
  obtain ⟨y,⟨k0,h0⟩,hy⟩ := hcut
  apply Classical.byContradiction
  intro hall
  have hfinite : ∀ k, ∃ f, B f ∧ ∀ w, Wk k w → ¬R y f w := by
    intro k
    have hky : Yk (max k k0) y := hY _ _ (by omega) _ h0
    apply Classical.byContradiction
    intro hnot
    apply hall
    refine ⟨max k k0,y,hky,?_⟩
    intro f hf
    apply Classical.byContradiction
    intro hnone
    apply hnot
    refine ⟨f,hf,?_⟩
    intro w hw hr
    exact hnone ⟨w,hW _ _ (by omega) _ hw,hr⟩
  obtain ⟨f,hf,hbad⟩ := hSat y hfinite
  obtain ⟨w,⟨j,hw⟩,hr⟩ := hy f hf
  exact hbad j w hw hr

-- Once a uniform stage exists, every larger stage is also valid.
theorem nested_bound_mono {Y F W : Type}
    (Yk : Nat → Y → Prop) (Wk : Nat → W → Prop)
    (B : F → Prop) (R : Y → F → W → Prop)
    (hY : ∀ i j, i≤j → ∀ y,Yk i y → Yk j y)
    (hW : ∀ i j, i≤j → ∀ w,Wk i w → Wk j w)
    (i j : Nat) (hij:i≤j)
    (hi : ∃ y,Yk i y ∧ ∀ f,B f → ∃ w,Wk i w ∧ R y f w) :
    ∃ y,Yk j y ∧ ∀ f,B f → ∃ w,Wk j w ∧ R y f w := by
  obtain ⟨y,hy,h⟩:=hi
  refine ⟨y,hY i j hij y hy,?_⟩
  intro f hf
  obtain ⟨w,hw,hr⟩:=h f hf
  exact ⟨w,hW i j hij w hw,hr⟩

-- Native record/capped clock dimensions are enough to control numeric
-- time and degree from the binary bit lengths of the actual witnesses.
theorem elapsed_from_record (t width pref : Nat) (hw:1≤width) :
    t≤pref+(t+1)*width+1 := by
  have h:=Nat.mul_le_mul_left (t+1) hw
  simp at h
  omega

theorem degree_from_clock (d t : Nat) :
    d≤(d+1)*(t+1)+1 := by
  have h:=Nat.mul_le_mul_left (d+1) (show 1≤t+1 by omega)
  simp at h
  omega

theorem elapsed_from_clock (d t : Nat) :
    t≤(d+1)*(t+1)+1 := by
  have h:=Nat.mul_le_mul_right (t+1) (show 1≤d+1 by omega)
  simp at h
  omega

theorem circuit_scale_bound (m t n B c : Nat)
    (hm:m≤B) (ht:t≤B) (hn:n≤B) :
    (m+t+n+2)^c ≤ (B+2)^(3*c) := by
  have h1:m+t+n+2≤3*(B+2):=by omega
  have h2:3≤(B+2)^2:=by
    rw [Nat.pow_succ,Nat.pow_one]
    have h:=Nat.mul_le_mul (show 2≤B+2 by omega) (show 2≤B+2 by omega)
    omega
  have h3:3*(B+2)≤(B+2)^3:=by
    rw [show (3:Nat)=2+1 by decide,Nat.pow_add,Nat.pow_one]
    exact Nat.mul_le_mul_right _ h2
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans h1 h3) c

theorem poly_compose (n a b : Nat) : ((n+2)^a)^b = (n+2)^(a*b) := by
  rw [Nat.pow_mul]

-- Classical existential choice can be provable without any particular
-- named candidate being provably correct. This is a concrete logical
-- toy schema, not an assertion about actual SAT.
inductive ToyCode (X : Type)
  | ordinary
  | exception (x : X)

def toyGood {X : Type} (Q : X → Prop) (c : ToyCode X) (input : X) : Prop :=
  match c with
  | .ordinary => Q input
  | .exception x => ¬Q x

theorem toy_exists {X : Type} (Q : X → Prop) :
    ∃ c : ToyCode X, ∀ x, toyGood Q c x := by
  classical
  by_cases h:∀ x,Q x
  · exact ⟨.ordinary,h⟩
  · have hn:∃ x,¬Q x:= by
      apply Classical.byContradiction
      intro hz
      apply h
      intro x
      apply Classical.byContradiction
      intro hx
      exact hz ⟨x,hx⟩
    obtain ⟨x,hx⟩:=hn
    exact ⟨.exception x,fun _=>hx⟩

theorem toy_ordinary_iff {X : Type} (Q : X → Prop) :
    (∀ x, toyGood Q (.ordinary : ToyCode X) x) ↔ ∀ x,Q x := Iff.rfl

theorem toy_exception_invalid {X : Type} (Q : X → Prop) (x : X) (hQ:Q x) :
    ¬∀ y, toyGood Q (.exception x) y := by
  intro h
  exact h x hQ

-- A finite standard disjunction of perfect search candidates can be
-- merged by trying them all and selecting a verified output.
theorem finite_merge {E F A : Type} (sat : F → Prop) (verify : F → A → Prop)
    (solve : E → F → A) (cs : List E)
    (h : ∃ c, c ∈ cs ∧ ∀ f,sat f → verify f (solve c f))
    (f : F) (hf : sat f) :
    ∃ c, c ∈ cs ∧ verify f (solve c f) := by
  obtain ⟨c,hc,hs⟩:=h
  exact ⟨c,hc,hs f hf⟩

-- A bounded search oracle that returns only verified yes answers is
-- enough to normalize the decision output, even for malformed words.
theorem exact_verdict {F A : Type} (sat : F → Prop)
    (verify : F → A → Prop) (solve : F → A)
    (hsound : ∀ f a, verify f a → sat f)
    (hcomplete : ∀ f,sat f → verify f (solve f))
    (f : F) : verify f (solve f) ↔ sat f :=
  ⟨hsound f _, hcomplete f⟩

#print axioms nested_bound
#print axioms nested_bound_mono
#print axioms elapsed_from_record
#print axioms degree_from_clock
#print axioms elapsed_from_clock
#print axioms circuit_scale_bound
#print axioms poly_compose
#print axioms toy_exists
#print axioms toy_ordinary_iff
#print axioms toy_exception_invalid
#print axioms finite_merge
#print axioms exact_verdict
end BoundedWitness1138
