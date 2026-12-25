/-!
L1022 abstract relative-coatom layer. Order assumptions are the actual
witness-degree lattice laws established at the handwritten native level;
this file does NOT establish that lattice, a hard anchor, a coatom, ANC,
or the finite-parameter model.
-/
namespace RelativeCoatom

universe u v w
variable {D : Type u}

structure LatticeLaws (le : D → D → Prop)
    (meet join : D → D → D) where
  trans : ∀ {x y z}, le x y → le y z → le x z
  meetLeft : ∀ x y, le (meet x y) x
  meetRight : ∀ x y, le (meet x y) y
  meetGLB : ∀ {z x y}, le z x → le z y → le z (meet x y)
  joinLeft : ∀ x y, le x (join x y)
  joinRight : ∀ x y, le y (join x y)
  joinLUB : ∀ {x y z}, le x z → le y z → le (join x y) z
  distrib : ∀ x y a, meet (join x y) a = join (meet x a) (meet y a)

structure Ideal (le : D → D → Prop) (join : D → D → D) where
  holds : D → Prop
  downward : ∀ {x y}, le x y → holds y → holds x
  joinClosed : ∀ {x y}, holds x → holds y → holds (join x y)

variable {le : D → D → Prop} {meet join : D → D → D}
variable (L : LatticeLaws le meet join)

/-- Interval coatom in a form avoiding equality/decidable order assumptions:
    if d lies weakly between b and A but is not ≤ b, then A ≤ d. -/
def IsRelativeCoatom (a b : D) : Prop :=
  le b a ∧ (¬ le a b) ∧
    (∀ d, le b d → le d a → (¬ le d b) → le a d)

def relativeIdeal (a b f : D) : Prop := le (meet f a) b

include L

theorem relative_downward {a b f g : D}
    (hfg : le f g) (hg : relativeIdeal (le := le) (meet := meet) a b g) :
    relativeIdeal (le := le) (meet := meet) a b f := by
  have hmeet : le (meet f a) (meet g a) :=
    L.meetGLB (L.trans (L.meetLeft f a) hfg) (L.meetRight f a)
  exact L.trans hmeet hg

theorem relative_join {a b f g : D}
    (hf : relativeIdeal (le := le) (meet := meet) a b f)
    (hg : relativeIdeal (le := le) (meet := meet) a b g) :
    relativeIdeal (le := le) (meet := meet) a b (join f g) := by
  unfold relativeIdeal
  rw [L.distrib]
  exact L.joinLUB hf hg

theorem outside_join_anchor {a b f : D}
    (co : IsRelativeCoatom (le := le) a b)
    (outside : ¬ relativeIdeal (le := le) (meet := meet) a b f) :
    le a (join f b) := by
  have below : le (join b (meet f a)) a :=
    L.joinLUB co.1 (L.meetRight f a)
  have strict : ¬ le (join b (meet f a)) b := by
    intro h
    exact outside (L.trans (L.joinRight b (meet f a)) h)
  have hit := co.2.2 (join b (meet f a)) (L.joinLeft _ _) below strict
  have last : le (join b (meet f a)) (join f b) :=
    L.joinLUB (L.joinRight f b) (L.trans (L.meetLeft f a) (L.joinLeft f b))
  exact L.trans hit last

/-- Relative ideal is maximal avoiding a, provided a ≤ meet a a
    (the displayed reflexive instance of the GLB law). -/
theorem relative_maximal {a b : D}
    (co : IsRelativeCoatom (le := le) a b) (reflA : le a a)
    (I : Ideal le join)
    (contains : ∀ f, relativeIdeal (le := le) (meet := meet) a b f → I.holds f)
    (avoid : ¬ I.holds a) :
    (¬ relativeIdeal (le := le) (meet := meet) a b a) ∧
    ∀ f, I.holds f → relativeIdeal (le := le) (meet := meet) a b f := by
  constructor
  · intro h
    exact co.2.1 (L.trans (L.meetGLB reflA reflA) h)
  · intro f hf
    classical
    apply Classical.byContradiction
    intro hnot
    have hb := contains b (L.meetLeft b a)
    exact avoid (I.downward (outside_join_anchor L co hnot) (I.joinClosed hf hb))

/-- Genuine disjunction branch extraction under absence of anchor witnesses.
    Types are represented words and the sum is the actual decoded branch. -/
def protectedFallback {WF : Type v} {WA : Type w}
    {F : WF → Prop} {A : WA → Prop}
    (absent : ∀ w, ¬ A w)
    (branch : Sum {w : WF // F w} {w : WA // A w}) :
    {w : WF // F w} :=
  match branch with
  | Sum.inl wf => wf
  | Sum.inr wa => False.elim (absent wa.val wa.property)

/-- Necessity: relative-positive equivalence plus descended negative join
    property in the interval force coatom. -/
theorem coatom_from_descents {a b : D} {P : D → Prop}
    (below : le b a) (proper : ¬ le a b)
    (posExact : ∀ d, P d ↔ le (meet d a) b)
    (negJoin : ∀ d, ¬ P d → le a (join (meet d a) b))
    (refl : ∀ d, le d d) :
    IsRelativeCoatom (le := le) a b := by
  refine ⟨below, proper, ?_⟩
  intro d bd da ndb
  have notPos : ¬ P d := by
    intro hp
    have hm := (posExact d).mp hp
    exact ndb (L.trans (L.meetGLB (refl d) da) hm)
  exact L.trans (negJoin d notPos) (L.joinLUB (L.meetLeft d a) bd)

#print axioms relative_downward
#print axioms relative_join
#print axioms outside_join_anchor
#print axioms relative_maximal
#print axioms protectedFallback
#print axioms coatom_from_descents

end RelativeCoatom
