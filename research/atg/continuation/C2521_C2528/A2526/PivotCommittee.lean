import Lean
namespace ATG.PivotCommittee2526

def combo {Y : Type} (M : Nat) (y : Y) :
    List (Nat × (Y → Nat)) → Nat
  | [] => 0
  | (a,f)::L => (a * f y + combo M y L) % M

theorem combo_zero {Y : Type} (M : Nat) (y : Y)
    (L : List (Nat × (Y → Nat))) (h : ∀ af∈L,af.2 y=0) :
    combo M y L=0 := by
  induction L with
  | nil => rfl
  | cons af L ih =>
    cases af with
    | mk a f =>
      have h1 : f y=0 := h (a,f) (by simp)
      have h2 : ∀ bf∈L,bf.2 y=0 := by
        intro bf hb
        exact h bf (List.mem_cons_of_mem _ hb)
      simp [combo,h1,ih h2]

def rowCombo {X Y : Type} (M : Nat) (B : X → Y → Nat)
    (y : Y) : List (Nat × X) → Nat
  | [] => 0
  | (a,x)::L => (a * B x y + rowCombo M B y L) % M

theorem rowCombo_zero {X Y : Type} (M : Nat) (B : X → Y → Nat)
    (y : Y) (L : List (Nat × X)) (h : ∀ ax∈L, B ax.2 y=0) :
    rowCombo M B y L=0 := by
  induction L with
  | nil => rfl
  | cons ax L ih =>
    cases ax with
    | mk a x =>
      have hx := h (a,x) (by simp)
      have ht : ∀ bx∈L,B bx.2 y=0 := by
        intro bx hb
        exact h bx (List.mem_cons_of_mem _ hb)
      simp [rowCombo,hx,ih ht]

/-- A nonzero residual cannot lie on an invalid row or column, once
both original and the correction have the required zero guards. -/
theorem residual_legal {X Y : Type} (B C : X → Y → Nat)
    (legalX : X → Prop) (legalY : Y → Prop)
    (hxB : ∀ x y,¬ legalX x → B x y=0)
    (hyB : ∀ x y,¬ legalY y → B x y=0)
    (hxC : ∀ x y,¬ legalX x → C x y=0)
    (hyC : ∀ x y,¬ legalY y → C x y=0)
    (x : X) (y : Y) (hn : B x y≠C x y) :
    legalX x ∧ legalY y := by
  classical
  constructor
  · by_cases hx : legalX x
    · exact hx
    · exact False.elim (hn (by rw [hxB x y hx,hxC x y hx]))
  · by_cases hy : legalY y
    · exact hy
    · exact False.elim (hn (by rw [hyB x y hy,hyC x y hy]))

/-- Exact sampled reconstruction with the remaining support coverage
implies a genuine selected failure committee if every column fails. -/
theorem committee_from_reconstruction {X Y : Type} (M : Nat)
    (B : X → Y → Nat) (fails : X → Y → Prop)
    (K : List X) (C : X → List (Nat × X))
    (supports : ∀ x ax,ax∈C x → ax.2∈K)
    (reconstruct : ∀ x y, B x y=rowCombo M B y (C x))
    (sound : ∀ x y,B x y≠0 → fails x y)
    (cover : ∀ y,(∃ x,fails x y)→∃ x,B x y≠0)
    (every : ∀ y,∃ x,fails x y) :
    ∀ y,∃ x∈K,fails x y := by
  classical
  intro y
  obtain ⟨a,ha⟩:=cover y (every y)
  by_cases h : ∃ x∈K,B x y≠0
  · obtain ⟨x,hx,hb⟩:=h
    exact ⟨x,hx,sound x y hb⟩
  · have hz : ∀ ax∈C a,B ax.2 y=0 := by
      intro ax hm
      by_cases hn : B ax.2 y=0
      · exact hn
      · exact False.elim (h ⟨ax.2,supports a ax hm,hn⟩)
    exact False.elim (ha (by rw [reconstruct a y,rowCombo_zero M B y (C a) hz]))

/-- Once an explicit linear separating functional vanishes on every
actual output, a single concrete nonzero target is omitted. -/
theorem omitted_target {D W R : Type} (g : D → W) (lin : W → R)
    (zero : R) (h : ∀ d,lin (g d)=zero) (t : W) (hn : lin t≠zero) :
    ¬ ∃ d,g d=t := by
  rintro ⟨d,hd⟩
  exact hn (by rw [←hd,h d])

#print axioms combo_zero
#print axioms rowCombo_zero
#print axioms residual_legal
#print axioms committee_from_reconstruction
#print axioms omitted_target
end ATG.PivotCommittee2526
