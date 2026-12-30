import Std
namespace ATG.G2684

structure VPair where
  a : Nat→Bool
  b : Nat→Bool

def zero : VPair := ⟨fun _=>false,fun _=>false⟩
def add (u v:VPair) : VPair := ⟨fun i=>u.a i != v.a i,fun i=>u.b i != v.b i⟩
def outer (u:VPair) (i j:Nat) : Bool := u.a i && u.b j
def aZero (u:VPair) : Prop := ∀ i,u.a i=false
def bZero (u:VPair) : Prop := ∀ j,u.b j=false

def mixed (u:VPair) : Prop := (∃ i,u.a i=true) ∧ (∃ j,u.b j=true)

/-- Exact second finite difference of an actual product bit on an affine
fiber. No assumption on the base point. -/
def second (base u v:VPair) (i j:Nat) : Bool :=
  ((outer (add (add base u) v) i j != outer (add base u) i j) !=
    (outer (add base v) i j != outer base i j))

theorem second_exact (base u v:VPair) (i j:Nat) :
    second base u v i j = ((u.a i && v.b j) != (v.a i && u.b j)) := by
  unfold second outer add
  simp only
  cases base.a i <;> cases base.b j <;>
  cases u.a i <;> cases u.b j <;>
  cases v.a i <;> cases v.b j <;> decide

theorem affine_forces_polar (base u v:VPair) (i j:Nat)
    (h:second base u v i j=false) :
    (u.a i && v.b j)=(v.a i && u.b j) := by
  rw [second_exact] at h
  cases h1 : (u.a i && v.b j) <;> cases h2 : (v.a i && u.b j) <;> simp_all

/-- If a direction has both projections nonzero, every polar-compatible
direction in characteristic two equals zero or that same direction. -/
theorem mixed_polar (u v:VPair) (hu:mixed u)
    (h:∀ i j,(u.a i && v.b j)=(v.a i && u.b j)) :
    v=zero ∨ v=u := by
  obtain ⟨⟨i0,hi⟩,⟨j0,hj⟩⟩:=hu
  have hsame : v.b j0=v.a i0:=by simpa [hi,hj] using h i0 j0
  cases hk:v.a i0 with
  | false =>
    left
    have hvb:v.b j0=false:=hsame.trans hk
    have ha:∀ i,v.a i=false:=by
      intro i
      simpa [hvb,hj] using (h i j0).symm
    have hb:∀ j,v.b j=false:=by
      intro j
      simpa [hi,hk] using h i0 j
    cases v with
    | mk a b =>
      have ea:a=(fun _=>false):=funext ha
      have eb:b=(fun _=>false):=funext hb
      simp [zero,ea,eb]
  | true =>
    right
    have hvb:v.b j0=true:=hsame.trans hk
    have ha:∀ i,v.a i=u.a i:=by
      intro i
      simpa [hvb,hj] using (h i j0).symm
    have hb:∀ j,v.b j=u.b j:=by
      intro j
      simpa [hi,hk] using h i0 j
    cases v with
    | mk a b =>
      cases u with
      | mk c d =>
        have ea:a=c:=funext ha
        have eb:b=d:=funext hb
        simp [ea,eb]

/-- A binary linear space on which the outer product is affine is either
one-sided, or is the two-element span of a single mixed direction. -/
theorem affine_space_class (U:VPair→Prop) (base:VPair)
    (closed:∀ u v,U u→U v→U (add u v))
    (affine:∀ u v,U u→U v→∀ i j,second base u v i j=false) :
    (∀ u,U u→aZero u) ∨ (∀ u,U u→bZero u) ∨
      (∃ u,U u ∧ mixed u ∧ ∀ v,U v→v=zero ∨ v=u) := by
  by_cases hm:∃ u,U u ∧ mixed u
  · obtain ⟨u,hu,hmu⟩:=hm
    exact Or.inr (Or.inr ⟨u,hu,hmu,fun v hv=>mixed_polar u v hmu
      (fun i j=>affine_forces_polar base u v i j (affine u v hu hv i j))⟩)
  · by_cases ha:∀ u,U u→aZero u
    · exact Or.inl ha
    · right;left
      have hx:∃ u,U u ∧ ∃ i,u.a i=true:=by
        by_cases he:∃ u,U u ∧ ∃ i,u.a i=true
        · exact he
        · exact False.elim (ha (by
            intro u hu i
            cases hi:u.a i
            · rfl
            · exact False.elim (he ⟨u,hu,i,hi⟩)))
      obtain ⟨u,hu,i,hi⟩:=hx
      have ub:bZero u:=by
        intro j
        cases hj:u.b j
        · rfl
        · exact False.elim (hm ⟨u,hu,⟨i,hi⟩,⟨j,hj⟩⟩)
      intro v hv j
      cases hj:v.b j
      · rfl
      · have va:aZero v:=by
          intro k
          cases hk:v.a k
          · rfl
          · exact False.elim (hm ⟨v,hv,⟨k,hk⟩,⟨j,hj⟩⟩)
        have hmix:mixed (add u v):=by
          exact ⟨⟨i,by simp [add,hi,va i]⟩,⟨j,by simp [add,ub j,hj]⟩⟩
        exact False.elim (hm ⟨add u v,closed u v hu hv,hmix⟩)

/-- For rank-one output matrices, nonzero factors over F2 are determined:
no hidden rescaling freedom except zero case. -/
theorem outer_nonzero_injective (u v:VPair) (hu:mixed u)
    (h:∀ i j,outer u i j=outer v i j) : u=v := by
  obtain ⟨⟨i0,hi⟩,⟨j0,hj⟩⟩:=hu
  have hboth: v.a i0=true ∧ v.b j0=true:=by
    have h' := h i0 j0
    simp [outer,hi,hj] at h'
    exact h'
  have ha:∀ i,u.a i=v.a i:=by
    intro i
    simpa [outer,hj,hboth.2] using h i j0
  have hb:∀ j,u.b j=v.b j:=by
    intro j
    simpa [outer,hi,hboth.1] using h i0 j
  cases u with
  | mk a b =>
    cases v with
    | mk c d =>
      have ea:a=c:=funext ha
      have eb:b=d:=funext hb
      simp [ea,eb]

#print axioms second_exact
#print axioms affine_forces_polar
#print axioms mixed_polar
#print axioms affine_space_class
#print axioms outer_nonzero_injective
end ATG.G2684
