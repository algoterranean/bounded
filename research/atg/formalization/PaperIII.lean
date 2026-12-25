import Std

/-!
# Paper III: verified abstract lattice and compact-cover arguments
The native bounded-arithmetic model and omission lemmas are not axiomatized.
Theorems below quantify over their explicit interfaces. See PAPER_III_STATUS.md.
-/
namespace ATGPaperIII

universe u v w z

abbrev Pred (α : Type u) := α → Prop
def Incl {α : Type u} (A B : Pred α) : Prop := ∀ ⦃x⦄, A x → B x
def Union {α : Type u} (A B : Pred α) : Pred α := fun x => A x ∨ B x
def Meet {α : Type u} (A B : Pred α) : Pred α := fun x => A x ∧ B x

theorem incl_refl {α : Type u} (A : Pred α) : Incl A A := by
  intro x h
  exact h
theorem incl_trans {α : Type u} {A B C : Pred α} (h₁ : Incl A B) (h₂ : Incl B C) :
    Incl A C := by
  intro x h
  exact h₂ (h₁ h)
theorem pred_ext {α : Type u} {A B : Pred α} (h : ∀ x, A x ↔ B x) : A = B := by
  funext x
  exact propext (h x)

/- Abstract grant-spectrum closure: the closure operator is an argument, not an axiom. -/
structure DedClosure (S : Type u) where
  close : Pred S → Pred S
  extensive : ∀ A, Incl A (close A)
  monotone : ∀ {A B}, Incl A B → Incl (close A) (close B)
  idem : ∀ A, close (close A) = close A

section GrantClosure
variable {A : Type u} {S : Type v}
variable (D : DedClosure S) (grant : A → S) (base : Pred S)
def seed (X : Pred A) : Pred S := fun s => base s ∨ ∃ a, X a ∧ grant a = s
def thy (X : Pred A) : Pred S := D.close (seed grant base X)
def spectrum (X : Pred A) : Pred A := fun a => thy D grant base X (grant a)

theorem seed_mono {X Y : Pred A} (h : Incl X Y) :
    Incl (seed grant base X) (seed grant base Y) := by
  intro s hs
  rcases hs with hb | ⟨a, ha, e⟩
  · exact Or.inl hb
  · exact Or.inr ⟨a, h ha, e⟩

theorem thy_mono {X Y : Pred A} (h : Incl X Y) :
    Incl (thy D grant base X) (thy D grant base Y) :=
  D.monotone (seed_mono grant base h)

theorem spectrum_extensive (X : Pred A) : Incl X (spectrum D grant base X) := by
  intro a ha
  exact D.extensive (seed grant base X) (Or.inr ⟨a, ha, rfl⟩)

theorem spectrum_mono {X Y : Pred A} (h : Incl X Y) :
    Incl (spectrum D grant base X) (spectrum D grant base Y) := by
  intro a ha
  exact thy_mono D grant base h ha

theorem thy_spectrum (X : Pred A) :
    thy D grant base (spectrum D grant base X) = thy D grant base X := by
  apply pred_ext
  intro s
  constructor
  · intro hs
    have hseed : Incl (seed grant base (spectrum D grant base X))
        (thy D grant base X) := by
      intro t ht
      rcases ht with hb | ⟨a, ha, e⟩
      · exact D.extensive (seed grant base X) (Or.inl hb)
      · subst t
        exact ha
    have hh := D.monotone hseed hs
    have hid : D.close (thy D grant base X) = thy D grant base X :=
      D.idem (seed grant base X)
    rw [hid] at hh
    exact hh
  · intro hs
    exact thy_mono D grant base (spectrum_extensive D grant base X) hs

theorem spectrum_idempotent (X : Pred A) :
    spectrum D grant base (spectrum D grant base X) = spectrum D grant base X := by
  funext a
  change thy D grant base (spectrum D grant base X) (grant a) =
    thy D grant base X (grant a)
  rw [thy_spectrum D grant base X]

theorem theory_order_iff_seed_in_spectrum (X Y : Pred A) :
    Incl (thy D grant base X) (thy D grant base Y) ↔
      Incl X (spectrum D grant base Y) := by
  constructor
  · intro h a ha
    exact h (spectrum_extensive D grant base X ha)
  · intro h
    have hh := thy_mono D grant base h
    rw [thy_spectrum D grant base Y] at hh
    exact hh

theorem theory_order_iff_spectrum (X Y : Pred A) :
    Incl (thy D grant base X) (thy D grant base Y) ↔
      Incl (spectrum D grant base X) (spectrum D grant base Y) := by
  constructor
  · intro h a ha
    exact h ha
  · intro h
    exact (theory_order_iff_seed_in_spectrum D grant base X Y).2
      (incl_trans (spectrum_extensive D grant base X) h)

end GrantClosure

/- Open-cut exact spectra: a separating index exists between ordered distinct cuts.
   The actual rational-density lemma is a parameter here. -/
section OpenCuts
variable {P : Type u} {A : Type v}
variable (le : P → P → Prop) (below : P → A → Prop)
variable (mono : ∀ {p q}, le p q → Incl (below p) (below q))
variable (separate : ∀ p q, ¬ le p q → ∃ a, below p a ∧ ¬ below q a)

include mono separate in
theorem cut_order (p q : P) :
    Incl (below p) (below q) ↔ le p q := by
  classical
  constructor
  · intro h
    by_cases hpq : le p q
    · exact hpq
    · obtain ⟨a, ha, hna⟩ := separate p q hpq
      exact False.elim (hna (h ha))
  · exact mono
end OpenCuts

/- Exact finite disjunction/spectrum interface. The analytic model results that
   establish clauseExact for the real native theories remain an obligation. -/
structure PointTheory (P : Type u) (A : Type v) (S : Type w) where
  le : P → P → Prop
  refl : ∀ p, le p p
  trans : ∀ {p q r}, le p q → le q r → le p r
  T : P → Pred S
  monotone : ∀ {p q}, le p q → Incl (T p) (T q)
  atom : P → A → Prop
  clause : List A → S
  clauseExact : ∀ p L, L ≠ [] →
    (T p (clause L) ↔ ∃ a, a ∈ L ∧ atom p a)
  separates : ∀ p q, ¬ le p q → ∃ a, atom p a ∧ ¬ atom q a

section PointOrder
variable {P : Type u} {A : Type v} {S : Type w} (R : PointTheory P A S)

def common (B : Pred P) : Pred S := fun s => ∀ p, B p → R.T p s
def upward (B : Pred P) : Pred P := fun q => ∃ p, B p ∧ R.le p q
def listSet (L : List P) : Pred P := fun p => p ∈ L

def atomCompact (B : Pred P) : Prop :=
  ∀ (D : Pred A),
    (∀ p, B p → ∃ a, D a ∧ R.atom p a) →
      ∃ L : List A, (∀ a, a ∈ L → D a) ∧
        (∀ p, B p → ∃ a, a ∈ L ∧ R.atom p a)

theorem finite_atomCompact (B : List P) : atomCompact R (listSet B) := by
  intro D cover
  induction B with
  | nil =>
    exact ⟨[], by simp, by simp [listSet]⟩
  | cons p ps ih =>
    obtain ⟨a, ha, hap⟩ := cover p (by simp [listSet])
    have tailCover : ∀ q, listSet ps q → ∃ c, D c ∧ R.atom q c := by
      intro q hq
      exact cover q (List.mem_cons_of_mem p hq)
    obtain ⟨L, hL, hcover⟩ := ih tailCover
    refine ⟨a :: L, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with he | hm
      · subst c
        exact ha
      · exact hL c hm
    · intro q hq
      rcases List.mem_cons.mp hq with he | hm
      · subst q
        exact ⟨a, List.mem_cons_self, hap⟩
      · obtain ⟨c, hc, ht⟩ := hcover q hm
        exact ⟨c, List.mem_cons_of_mem a hc, ht⟩

theorem dominance_iff_upward (B C : Pred P) :
    (∀ q, C q → ∃ p, B p ∧ R.le p q) ↔ Incl (upward R C) (upward R B) := by
  constructor
  · intro h q hq
    obtain ⟨v, hv, hvq⟩ := hq
    obtain ⟨p, hp, hpv⟩ := h v hv
    exact ⟨p, hp, R.trans hpv hvq⟩
  · intro h q hq
    exact h ⟨q, hq, R.refl q⟩

theorem common_order (B C : Pred P) (hne : ∃ p, B p)
    (hc : atomCompact R B) :
    Incl (common R B) (common R C) ↔
      ∀ q, C q → ∃ p, B p ∧ R.le p q := by
  classical
  constructor
  · intro h q hq
    apply Classical.byContradiction
    intro hn
    let D : Pred A := fun a => ¬ R.atom q a
    have cover : ∀ p, B p → ∃ a, D a ∧ R.atom p a := by
      intro p hp
      have hnle : ¬ R.le p q := fun hh => hn ⟨p, hp, hh⟩
      obtain ⟨a, ha, hna⟩ := R.separates p q hnle
      exact ⟨a, hna, ha⟩
    obtain ⟨L, hL, hcover⟩ := hc D cover
    have hLne : L ≠ [] := by
      intro he
      obtain ⟨p, hp⟩ := hne
      obtain ⟨a, ha, _⟩ := hcover p hp
      simp [he] at ha
    have hcommon : common R B (R.clause L) := by
      intro p hp
      exact (R.clauseExact p L hLne).2 (hcover p hp)
    have hqcl := h hcommon q hq
    obtain ⟨a, ha, hqa⟩ := (R.clauseExact q L hLne).1 hqcl
    exact hL a ha hqa
  · intro h s hs q hq
    obtain ⟨p, hp, hpq⟩ := h q hq
    exact R.monotone hpq (hs p hp)

theorem finite_common_order (B C : List P) (h : B ≠ []) :
    Incl (common R (listSet B)) (common R (listSet C)) ↔
      Incl (upward R (listSet C)) (upward R (listSet B)) := by
  have hn : ∃ p, listSet B p := by
    cases B with
    | nil => exact False.elim (h rfl)
    | cons p ps => exact ⟨p, List.mem_cons_self⟩
  rw [common_order R _ _ hn (finite_atomCompact R B)]
  exact dominance_iff_upward R _ _
  
theorem common_union (B C : Pred P) :
    common R (Union B C) = Meet (common R B) (common R C) := by
  apply pred_ext
  intro s
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨hB, hC⟩ p hp
    exact hp.elim (hB p) (hC p)

theorem upward_union (B C : Pred P) :
    upward R (Union B C) = Union (upward R B) (upward R C) := by
  apply pred_ext
  intro q
  constructor
  · rintro ⟨p, hp, hpq⟩
    exact hp.elim (fun h => Or.inl ⟨p,h,hpq⟩) (fun h => Or.inr ⟨p,h,hpq⟩)
  · intro h
    rcases h with ⟨p,h,hpq⟩ | ⟨p,h,hpq⟩
    · exact ⟨p, Or.inl h, hpq⟩
    · exact ⟨p, Or.inr h, hpq⟩

def maxFamily (j : P → P → P) (B C : Pred P) : Pred P :=
  fun q => ∃ u v, B u ∧ C v ∧ j u v = q

theorem upward_max (j : P → P → P)
    (jl : ∀ u v, R.le u (j u v)) (jr : ∀ u v, R.le v (j u v))
    (least : ∀ u v q, R.le u q → R.le v q → R.le (j u v) q)
    (B C : Pred P) :
    upward R (maxFamily j B C) = Meet (upward R B) (upward R C) := by
  apply pred_ext
  intro q
  constructor
  · rintro ⟨p, ⟨u,v,hu,hv,e⟩,hpq⟩
    subst p
    exact ⟨⟨u,hu,R.trans (jl u v) hpq⟩, ⟨v,hv,R.trans (jr u v) hpq⟩⟩
  · rintro ⟨⟨u,hu,huq⟩,⟨v,hv,hvq⟩⟩
    exact ⟨j u v, ⟨u,v,hu,hv,rfl⟩, least u v q huq hvq⟩

end PointOrder

/- Semantic compact presentation. Model supports and covers are explicit premises;
   their role is exactly the logical finitary proof and Euclidean compactness parts. -/
structure SemResource (P : Type u) (A : Type v) (S : Type w) (M : Type z) where
  base : Pred M
  holds : P → A → Prop
  atomTrue : M → A → Prop
  sat : M → S → Prop
  clause : List A → S
  clauseSat : ∀ m L, sat m (clause L) ↔ ∃ a, a ∈ L ∧ atomTrue m a

section Semantics
variable {P : Type u} {A : Type v} {S : Type w} {M : Type z}
variable (R : SemResource P A S M)

def theory (p : P) : Pred S :=
  fun s => ∀ m, R.base m → (∀ a, R.holds p a → R.atomTrue m a) → R.sat m s
def scommon (B : Pred P) : Pred S :=
  fun s => ∀ p, B p → theory R p s
def clauseCommon (B : Pred P) (L : List A) : Prop :=
  ∀ p, B p → ∃ a, a ∈ L ∧ R.holds p a
def presentation (B : Pred P) : Pred S :=
  fun s => ∀ m, R.base m →
    (∀ L, clauseCommon R B L → ∃ a, a ∈ L ∧ R.atomTrue m a) → R.sat m s

def hasFiniteSupport : Prop :=
  ∀ p s, theory R p s →
    ∃ L : List A, (∀ a, a ∈ L → R.holds p a) ∧
      ∀ m, R.base m → (∀ a, a ∈ L → R.atomTrue m a) → R.sat m s

def conjCompact (B : Pred P) : Prop :=
  ∀ Good : Pred (List A),
    (∀ p, B p → ∃ L, Good L ∧ ∀ a, a ∈ L → R.holds p a) →
      ∃ LL : List (List A), (∀ L, L ∈ LL → Good L) ∧
        ∀ p, B p → ∃ L, L ∈ LL ∧ ∀ a, a ∈ L → R.holds p a

theorem finite_conjCompact (ps : List P) :
    conjCompact R (fun p => p ∈ ps) := by
  intro Good cover
  induction ps with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons p ps ih =>
    obtain ⟨L,hg,hp⟩ := cover p List.mem_cons_self
    have tail : ∀ q, q ∈ ps → ∃ L, Good L ∧ ∀ a, a ∈ L → R.holds q a :=
      fun q hq => cover q (List.mem_cons_of_mem p hq)
    obtain ⟨LL,hLL,hcover⟩ := ih tail
    refine ⟨L::LL, ?_, ?_⟩
    · intro K hk
      rcases List.mem_cons.mp hk with he | hm
      · subst K
        exact hg
      · exact hLL K hm
    · intro q hq
      rcases List.mem_cons.mp hq with he | hm
      · subst q
        exact ⟨L,List.mem_cons_self,hp⟩
      · obtain ⟨K,hK,ht⟩ := hcover q hm
        exact ⟨K,List.mem_cons_of_mem L hK,ht⟩

/-- Finite choice of a violating atom from each violating conjunction. -/
theorem choose_bad_atoms {X : Type u} (truth : Pred X) (LL : List (List X))
    (h : ∀ L, L ∈ LL → ∃ a, a ∈ L ∧ ¬ truth a) :
    ∃ K : List X, (∀ a, a ∈ K → ¬ truth a) ∧
      ∀ L, L ∈ LL → ∃ a, a ∈ L ∧ a ∈ K := by
  induction LL with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons L LL ih =>
    obtain ⟨a,ha,hna⟩ := h L List.mem_cons_self
    have ht : ∀ M, M ∈ LL → ∃ x, x ∈ M ∧ ¬ truth x :=
      fun M hM => h M (List.mem_cons_of_mem L hM)
    obtain ⟨K,hK,hcover⟩ := ih ht
    refine ⟨a::K, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with he | hm
      · subst x
        exact hna
      · exact hK x hm
    · intro M hM
      rcases List.mem_cons.mp hM with he | hm
      · subst M
        exact ⟨a,ha,List.mem_cons_self⟩
      · obtain ⟨x,hx,hxK⟩ := hcover M hm
        exact ⟨x,hx,List.mem_cons_of_mem a hxK⟩

/-- The abstract compact common-clause presentation (semantic version). -/
theorem compact_presentation (B : Pred P) (hsupp : hasFiniteSupport R)
    (hcompact : conjCompact R B) : scommon R B = presentation R B := by
  classical
  apply pred_ext
  intro s
  constructor
  · intro hs m hm hclauses
    let Good : Pred (List A) := fun L =>
      ∀ m', R.base m' → (∀ a, a ∈ L → R.atomTrue m' a) → R.sat m' s
    have cover : ∀ p, B p → ∃ L, Good L ∧ ∀ a, a ∈ L → R.holds p a := by
      intro p hp
      obtain ⟨L,hL,hproof⟩ := hsupp p s (hs p hp)
      exact ⟨L,hproof,hL⟩
    obtain ⟨LL,hGood,hcover⟩ := hcompact Good cover
    by_cases hh : ∃ L, L ∈ LL ∧ ∀ a, a ∈ L → R.atomTrue m a
    · obtain ⟨L,hL,hmL⟩ := hh
      exact hGood L hL m hm hmL
    · have hbad : ∀ L, L ∈ LL → ∃ a, a ∈ L ∧ ¬ R.atomTrue m a := by
        intro L hL
        apply Classical.byContradiction
        intro hn
        apply hh
        refine ⟨L,hL,?_⟩
        intro a ha
        by_cases hat : R.atomTrue m a
        · exact hat
        · exact False.elim (hn ⟨a,ha,hat⟩)
      obtain ⟨K,hK,hselect⟩ := choose_bad_atoms (R.atomTrue m) LL hbad
      have hcommons : clauseCommon R B K := by
        intro p hp
        obtain ⟨L,hL,hpL⟩ := hcover p hp
        obtain ⟨a,ha,haK⟩ := hselect L hL
        exact ⟨a,haK,hpL a ha⟩
      obtain ⟨a,ha,hat⟩ := hclauses K hcommons
      exact False.elim (hK a ha hat)
  · intro hs p hp m hm hmAtoms
    apply hs m hm
    intro L hL
    obtain ⟨a,ha,haT⟩ := hL p hp
    exact ⟨a,ha,hmAtoms a haT⟩

theorem common_clause_theorem (B : Pred P) (L : List A)
    (h : clauseCommon R B L) : scommon R B (R.clause L) := by
  intro p hp m hm hat
  obtain ⟨a,ha,hap⟩ := h p hp
  exact (R.clauseSat m L).2 ⟨a,ha,hat a hap⟩

def semJoin (F G : Pred S) : Pred S :=
  fun s => ∀ m, R.base m →
    (∀ t, F t → R.sat m t) → (∀ t, G t → R.sat m t) → R.sat m s

def sMaxFamily (j : P → P → P) (B C : Pred P) : Pred P :=
  fun q => ∃ u v, B u ∧ C v ∧ j u v = q

theorem semantic_finite_join (j : P → P → P)
    (split : ∀ u v a, R.holds (j u v) a ↔ R.holds u a ∨ R.holds v a)
    (B C : Pred P) (hsupp : hasFiniteSupport R)
    (hcompact : conjCompact R (sMaxFamily j B C)) :
    semJoin R (scommon R B) (scommon R C) = scommon R (sMaxFamily j B C) := by
  classical
  apply pred_ext
  intro s
  constructor
  · intro hs p hp m hm hAtoms
    obtain ⟨u,v,hu,hv,e⟩ := hp
    subst p
    apply hs m hm
    · intro t ht
      exact ht u hu m hm (fun a ha => hAtoms a ((split u v a).2 (Or.inl ha)))
    · intro t ht
      exact ht v hv m hm (fun a ha => hAtoms a ((split u v a).2 (Or.inr ha)))
  · intro hs m hm hmB hmC
    have hprs : presentation R (sMaxFamily j B C) s := by
      rw [← compact_presentation R _ hsupp hcompact]
      exact hs
    apply hprs m hm
    intro L hL
    by_cases hB : clauseCommon R B L
    · exact (R.clauseSat m L).1 (hmB (R.clause L) (common_clause_theorem R B L hB))
    · have hC : clauseCommon R C L := by
        intro v hv
        apply Classical.byContradiction
        intro hn
        apply hB
        intro u hu
        obtain ⟨a,ha,hat⟩ := hL (j u v) ⟨u,v,hu,hv,rfl⟩
        rcases (split u v a).1 hat with h1 | h2
        · exact ⟨a,ha,h1⟩
        · exact False.elim (hn ⟨a,ha,h2⟩)
      exact (R.clauseSat m L).1 (hmC (R.clause L) (common_clause_theorem R C L hC))

end Semantics

/- Arbitrary joins: the last finite-failure compactness step is made explicit. -/
section ArbitraryJoin
variable {P : Type u} {A : Type v} {S : Type w} {M : Type z} {I : Type}
variable (R : SemResource P A S M)

def indexedIntersection (U : I → Pred P) : Pred P := fun p => ∀ i, U i p
def listIntersection (U : I → Pred P) (J : List I) : Pred P :=
  fun p => ∀ i, i ∈ J → U i p
def semJoins (T : I → Pred S) : Pred S :=
  fun s => ∀ m, R.base m → (∀ i t, T i t → R.sat m t) → R.sat m s

theorem finite_failure (U : I → Pred P) (j : P → P → P)
    (leftUp : ∀ i u v, U i u → U i (j u v))
    (rightUp : ∀ i u v, U i v → U i (j u v))
    (split : ∀ u v a, R.holds (j u v) a ↔ R.holds u a ∨ R.holds v a)
    (i₀ : I) (L : List A)
    (fail : ∀ i, ∃ p, U i p ∧ ∀ a, a ∈ L → ¬ R.holds p a)
    (J : List I) :
    ∃ p, listIntersection U J p ∧ ∀ a, a ∈ L → ¬ R.holds p a := by
  induction J with
  | nil =>
    obtain ⟨p,hp,hf⟩ := fail i₀
    exact ⟨p, by simp [listIntersection], hf⟩
  | cons i J ih =>
    obtain ⟨u,hu,hfu⟩ := fail i
    obtain ⟨v,hv,hfv⟩ := ih
    refine ⟨j u v, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with he | hl
      · subst k
        exact leftUp i u v hu
      · exact rightUp k u v (hv k hl)
    · intro a ha h
      rcases (split u v a).1 h with h1 | h2
      · exact hfu a ha h1
      · exact hfv a ha h2

theorem semantic_arbitrary_join (U : I → Pred P) (j : P → P → P)
    (leftUp : ∀ i u v, U i u → U i (j u v))
    (rightUp : ∀ i u v, U i v → U i (j u v))
    (split : ∀ u v a, R.holds (j u v) a ↔ R.holds u a ∨ R.holds v a)
    (i₀ : I) (hsupp : hasFiniteSupport R)
    (hcompact : conjCompact R (indexedIntersection U))
    (hfinite : ∀ L, clauseCommon R (indexedIntersection U) L →
      ∃ J : List I, clauseCommon R (listIntersection U J) L) :
    semJoins R (fun i => scommon R (U i)) = scommon R (indexedIntersection U) := by
  classical
  apply pred_ext
  intro s
  constructor
  · intro hs p hp m hm hAtoms
    apply hs m hm
    intro i t ht
    exact ht p (hp i) m hm hAtoms
  · intro hs m hm hmods
    have hprs : presentation R (indexedIntersection U) s := by
      rw [← compact_presentation R _ hsupp hcompact]
      exact hs
    apply hprs m hm
    intro L hL
    obtain ⟨J,hJ⟩ := hfinite L hL
    have hgood : ∃ i, clauseCommon R (U i) L := by
      apply Classical.byContradiction
      intro hn
      have hfail : ∀ i, ∃ p, U i p ∧ ∀ a, a ∈ L → ¬ R.holds p a := by
        intro i
        apply Classical.byContradiction
        intro hbad
        apply hn
        refine ⟨i,?_⟩
        intro p hp
        apply Classical.byContradiction
        intro hnone
        apply hbad
        exact ⟨p,hp,fun a ha hat => hnone ⟨a,ha,hat⟩⟩
      obtain ⟨p,hp,hnot⟩ := finite_failure R U j leftUp rightUp split i₀ L hfail J
      obtain ⟨a,ha,hat⟩ := hJ p hp
      exact hnot a ha hat
    obtain ⟨i,hi⟩ := hgood
    exact (R.clauseSat m L).1 (hmods i (R.clause L) (common_clause_theorem R (U i) L hi))

end ArbitraryJoin

/- Directed families: finite proofs and upward inclusion commute. -/
section Directed
variable {S : Type u} {I : Type v}
def indexedUnion (U : I → Pred S) : Pred S := fun s => ∃ i, U i s

def IsDirected (U : I → Pred S) : Prop :=
  ∀ i j, ∃ k, Incl (U i) (U k) ∧ Incl (U j) (U k)

theorem finite_in_directed (U : I → Pred S) (hd : IsDirected U) (i₀ : I)
    (L : List S) (h : ∀ s, s ∈ L → indexedUnion U s) :
    ∃ i, ∀ s, s ∈ L → U i s := by
  induction L with
  | nil => exact ⟨i₀, by simp⟩
  | cons a L ih =>
    obtain ⟨i,hi⟩ := h a List.mem_cons_self
    obtain ⟨j,hj⟩ := ih (fun s hs => h s (List.mem_cons_of_mem a hs))
    obtain ⟨k,hik,hjk⟩ := hd i j
    refine ⟨k,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with he | hm
    · subst s
      exact hik hi
    · exact hjk (hj s hm)

def Finitary (D : DedClosure S) : Prop :=
  ∀ A s, D.close A s →
    ∃ L : List S, (∀ t, t ∈ L → A t) ∧ D.close (fun t => t ∈ L) s

theorem directed_closure (D : DedClosure S) (fin : Finitary D)
    (U : I → Pred S) (hd : IsDirected U) (i₀ : I) :
    D.close (indexedUnion U) = indexedUnion (fun i => D.close (U i)) := by
  apply pred_ext
  intro s
  constructor
  · intro h
    obtain ⟨L,hL,hproof⟩ := fin _ s h
    obtain ⟨i,hi⟩ := finite_in_directed U hd i₀ L hL
    exact ⟨i,D.monotone (by intro t ht; exact hi t ht) hproof⟩
  · rintro ⟨i,hi⟩
    exact D.monotone (by intro t h; exact ⟨i,h⟩) hi
end Directed

/- Concrete interval order used for the finite crossed-generator counting.
   Full symbolic Catalan enumeration remains a proof obligation. -/
namespace Intervals
structure Interval where
  l : Nat
  r : Nat
  valid : l ≤ r
deriving DecidableEq

def Below (I J : Interval) : Prop := J.l ≤ I.l ∧ I.r ≤ J.r

def join (I J : Interval) : Interval :=
  ⟨min I.l J.l, max I.r J.r, by
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans I.valid (Nat.le_max_left _ _))⟩

theorem join_left (I J : Interval) : Below I (join I J) :=
  ⟨Nat.min_le_left _ _, Nat.le_max_left _ _⟩
theorem join_right (I J : Interval) : Below J (join I J) :=
  ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩
theorem join_least (I J K : Interval) (hi : Below I K) (hj : Below J K) :
    Below (join I J) K := by
  exact ⟨Nat.le_min.mpr ⟨hi.1,hj.1⟩, Nat.max_le.mpr ⟨hi.2,hj.2⟩⟩

theorem crossed_iff (I J : Interval) (h : I.l < J.l) :
    (¬ Below I J ∧ ¬ Below J I) ↔ I.r < J.r := by
  unfold Below
  omega

def singleton (i : Nat) : Interval := ⟨i,i,Nat.le_refl _⟩
theorem endpoint_join (I : Interval) : join (singleton I.l) (singleton I.r) = I := by
  cases I with
  | mk l r h =>
    simp [join,singleton,Nat.min_eq_left h,Nat.max_eq_right h]

/-- Every profile pair arises from one interval or two singleton intervals. -/
theorem profile_realized (i j : Nat) :
    (∃ I : Interval, I.r = i ∧ I.l = j) ∨
    (∃ I J : Interval, (¬ Below I J ∧ ¬ Below J I) ∧
      min I.r J.r = i ∧ max I.l J.l = j) := by
  by_cases h : j ≤ i
  · exact Or.inl ⟨⟨j,i,h⟩,rfl,rfl⟩
  · have hi : i < j := by omega
    refine Or.inr ⟨singleton i,singleton j,?_,?_,?_⟩
    · change (¬ (j ≤ i ∧ i ≤ j) ∧ ¬ (i ≤ j ∧ j ≤ i))
      omega
    · exact Nat.min_eq_left (Nat.le_of_lt hi)
    · exact Nat.max_eq_right (Nat.le_of_lt hi)

/-- Executable endpoint-pair enumeration, corresponding to the two sorted masks. -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a::as => let ss := subsets as; ss ++ ss.map (fun s => a::s)

def goodPair (L R : List Nat) : Bool :=
  L.length == R.length && (List.zip L R).all (fun (l,r) => decide (l ≤ r))

def pairCount (n : Nat) : Nat :=
  let ss := subsets (List.range n)
  ((ss.flatMap (fun L => ss.filter (fun R => goodPair L R))).length) - 1

theorem count_one : pairCount 1 = 1 := by decide
theorem count_two : pairCount 2 = 4 := by decide
theorem count_three : pairCount 3 = 13 := by decide
theorem count_four : pairCount 4 = 41 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count_five : pairCount 5 = 131 := by decide

end Intervals

/- Finite controlling probes for crossed open-cut antichains.
   S,T are strict-spectrum predicates; the rational gap construction is separate. -/
section Probe
variable {A : Type u} {B : Type v}
variable (S : Nat → A → Prop) (T : Nat → B → Prop)

theorem left_probe (n j : Nat) (hj : j < n) (a : A) (b : B)
    (smono : ∀ i, j ≤ i → S j a → S i a)
    (probe : ∀ i, i < n → (T i b ↔ i < j)) :
    (∀ i, i < n → S i a ∨ T i b) ↔ S j a := by
  constructor
  · intro h
    rcases h j hj with hs | ht
    · exact hs
    · have hh := (probe j hj).1 ht
      omega
  · intro hs i hi
    by_cases hij : i < j
    · exact Or.inr ((probe i hi).2 hij)
    · exact Or.inl (smono i (by omega) hs)

theorem right_probe (n j : Nat) (hj : j < n) (a : A) (b : B)
    (tmono : ∀ i, i ≤ j → T j b → T i b)
    (probe : ∀ i, i < n → (S i a ↔ j < i)) :
    (∀ i, i < n → S i a ∨ T i b) ↔ T j b := by
  constructor
  · intro h
    rcases h j hj with hs | ht
    · have hh := (probe j hj).1 hs
      omega
    · exact ht
  · intro ht i hi
    by_cases hij : j < i
    · exact Or.inl ((probe i hi).2 hij)
    · exact Or.inr (tmono i (by omega) ht)
end Probe

section FixedSpectrum
variable {A : Type u} {S : Type v} (D : DedClosure S) (grant : A → S) (base : Pred S)

theorem spectrum_fixed_meet (X Y : Pred A)
    (hx : spectrum D grant base X = X) (hy : spectrum D grant base Y = Y) :
    spectrum D grant base (Meet X Y) = Meet X Y := by
  apply pred_ext
  intro a
  constructor
  · intro ha
    have h1 := spectrum_mono D grant base (X := Meet X Y) (Y := X)
      (by intro x h; exact h.1) ha
    have h2 := spectrum_mono D grant base (X := Meet X Y) (Y := Y)
      (by intro x h; exact h.2) ha
    rw [hx] at h1
    rw [hy] at h2
    exact ⟨h1,h2⟩
  · intro h
    exact spectrum_extensive D grant base (Meet X Y) h
end FixedSpectrum

section Selection
variable {P : Type u} {A : Type v} {S : Type w}

def selected (l r : P) (q : Nat → P) (B : Pred Nat) : Pred P :=
  fun p => p = l ∨ p = r ∨ ∃ n, B n ∧ p = q n

theorem selected_order (l r : P) (q : Nat → P)
    (inj : ∀ {i j}, q i = q j → i = j)
    (left : ∀ n, q n ≠ l) (right : ∀ n, q n ≠ r)
    (B C : Pred Nat) :
    Incl (selected l r q B) (selected l r q C) ↔ Incl B C := by
  constructor
  · intro h n hn
    have hs := h (show selected l r q B (q n) from Or.inr (Or.inr ⟨n,hn,rfl⟩))
    rcases hs with h1 | h2 | ⟨j,hj,e⟩
    · exact False.elim (left n h1)
    · exact False.elim (right n h2)
    · have he := inj e
      subst j
      exact hj
  · intro h p hp
    rcases hp with hl | hr | ⟨n,hn,e⟩
    · exact Or.inl hl
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨n,h hn,e⟩)

/-- Opposite order on an antichain, and all binary subset selections. -/
theorem selected_common_order (R : PointTheory P A S) (l r : P) (q : Nat → P)
    (inj : ∀ {i j}, q i = q j → i = j)
    (left : ∀ n, q n ≠ l) (right : ∀ n, q n ≠ r)
    (anti : ∀ u v, selected l r q (fun _ => True) u →
      selected l r q (fun _ => True) v → R.le u v → u = v)
    (B C : Pred Nat) (hcompact : atomCompact R (selected l r q B)) :
    Incl (common R (selected l r q B)) (common R (selected l r q C)) ↔ Incl C B := by
  have hn : ∃ p, selected l r q B p := ⟨l,Or.inl rfl⟩
  rw [common_order R _ _ hn hcompact]
  rw [← selected_order l r q inj left right C B]
  constructor
  · intro h v hv
    obtain ⟨u,hu,huv⟩ := h v hv
    have hU := (selected_order l r q inj left right B (fun _ => True)).2
      (by intro i hi; trivial) hu
    have hV := (selected_order l r q inj left right C (fun _ => True)).2
      (by intro i hi; trivial) hv
    have he := anti u v hU hV huv
    subst u
    exact hu
  · intro h v hv
    exact ⟨v,h hv,R.refl v⟩

theorem selected_common_membership (R : PointTheory P A S) (l r : P) (q : Nat → P)
    (B : Pred Nat) (s : S) :
    common R (selected l r q B) s ↔
      R.T l s ∧ R.T r s ∧ (∀ n, B n → R.T (q n) s) := by
  constructor
  · intro h
    refine ⟨h l (Or.inl rfl),h r (Or.inr (Or.inl rfl)),?_⟩
    intro n hn
    exact h (q n) (Or.inr (Or.inr ⟨n,hn,rfl⟩))
  · rintro ⟨hl,hr,hq⟩ p hp
    rcases hp with e | e | ⟨n,hn,e⟩
    · subst p
      exact hl
    · subst p
      exact hr
    · subst p
      exact hq n hn

theorem finite_tail_query (R : PointTheory P A S) (l r : P) (q : Nat → P)
    (B : Pred Nat) (s : S) (k : Nat)
    (tail : ∀ n, k ≤ n → R.T (q n) s) :
    common R (selected l r q B) s ↔
      R.T l s ∧ R.T r s ∧ (∀ n, n < k → B n → R.T (q n) s) := by
  rw [selected_common_membership R l r q B s]
  constructor
  · rintro ⟨hl,hr,ha⟩
    exact ⟨hl,hr,fun n _ hn => ha n hn⟩
  · rintro ⟨hl,hr,ha⟩
    refine ⟨hl,hr,?_⟩
    intro n hn
    by_cases hk : n < k
    · exact ha n hk hn
    · exact tail n (by omega)

/-- A fixed membership query is insensitive to changes past a proved tail cutoff. -/
theorem finite_query_continuity (R : PointTheory P A S) (l r : P) (q : Nat → P)
    (B C : Pred Nat) (s : S) (k : Nat)
    (tail : ∀ n, k ≤ n → R.T (q n) s)
    (agree : ∀ n, n < k → (B n ↔ C n)) :
    common R (selected l r q B) s ↔ common R (selected l r q C) s := by
  rw [finite_tail_query R l r q B s k tail, finite_tail_query R l r q C s k tail]
  constructor
  · rintro ⟨hl,hr,h⟩
    exact ⟨hl,hr,fun n hn hc => h n hn ((agree n hn).2 hc)⟩
  · rintro ⟨hl,hr,h⟩
    exact ⟨hl,hr,fun n hn hb => h n hn ((agree n hn).1 hb)⟩

end Selection

/- Every finite term normalizes to a finitely generated upper set. -/
inductive LatticeTerm (P : Type u) where
  | point : P → LatticeTerm P
  | meet : LatticeTerm P → LatticeTerm P → LatticeTerm P
  | join : LatticeTerm P → LatticeTerm P → LatticeTerm P

section NormalForm
variable {P : Type u} {A : Type v} {S : Type w}
variable (R : PointTheory P A S) (j : P → P → P)

def normalize : LatticeTerm P → List P
  | .point p => [p]
  | .meet a b => normalize a ++ normalize b
  | .join a b => (normalize a).flatMap (fun u => (normalize b).map (j u))

def upperEval : LatticeTerm P → Pred P
  | .point p => upward R (fun q => q = p)
  | .meet a b => Union (upperEval a) (upperEval b)
  | .join a b => Meet (upperEval a) (upperEval b)

theorem listSet_append (L K : List P) :
    listSet (L ++ K) = Union (listSet L) (listSet K) := by
  apply pred_ext
  intro q
  exact List.mem_append

theorem listSet_pairMax (L K : List P) :
    listSet (L.flatMap (fun u => K.map (j u))) = maxFamily j (listSet L) (listSet K) := by
  apply pred_ext
  intro q
  constructor
  · intro h
    obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hm
    exact ⟨u,v,hu,hv,e⟩
  · rintro ⟨u,v,hu,hv,e⟩
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,e⟩⟩

theorem finite_normal_form
    (jl : ∀ u v, R.le u (j u v)) (jr : ∀ u v, R.le v (j u v))
    (least : ∀ u v q, R.le u q → R.le v q → R.le (j u v) q)
    (e : LatticeTerm P) :
    upward R (listSet (normalize j e)) = upperEval R e := by
  induction e with
  | point p =>
    have h : listSet [p] = (fun q => q = p) := by
      funext q
      exact propext List.mem_singleton
    simp [normalize,upperEval,h]
  | meet a b iha ihb =>
    simp only [normalize,upperEval]
    rw [listSet_append,upward_union,iha,ihb]
  | join a b iha ihb =>
    simp only [normalize,upperEval]
    rw [listSet_pairMax,upward_max R j jl jr least,iha,ihb]

theorem normalize_nonempty (e : LatticeTerm P) : normalize j e ≠ [] := by
  induction e with
  | point p => simp [normalize]
  | meet a b ha hb => simp [normalize,ha]
  | join a b ha hb =>
    simp only [normalize]
    have hA : ∃ u, u ∈ normalize j a := by
      cases h : normalize j a with
      | nil => exact False.elim (ha h)
      | cons u us => exact ⟨u,List.mem_cons_self⟩
    have hB : ∃ v, v ∈ normalize j b := by
      cases h : normalize j b with
      | nil => exact False.elim (hb h)
      | cons v vs => exact ⟨v,List.mem_cons_self⟩
    obtain ⟨u,hu⟩ := hA
    obtain ⟨v,hv⟩ := hB
    have hmem : j u v ∈ (normalize j a).flatMap (fun u => (normalize j b).map (j u)) :=
      List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
    intro he
    simp [he] at hmem

end NormalForm

namespace Intervals

theorem sorted_endpoints_iff_antichain (L : List Interval)
    (hleft : L.Pairwise (fun a b => a.l < b.l)) :
    L.Pairwise (fun a b => ¬ Below a b ∧ ¬ Below b a) ↔
      L.Pairwise (fun a b => a.r < b.r) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hleft
    rcases hleft with ⟨hfirst,htail⟩
    rw [List.pairwise_cons,List.pairwise_cons,ih htail]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨fun b hb => (crossed_iff a b (hfirst b hb)).1 (h1 b hb), h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨fun b hb => (crossed_iff a b (hfirst b hb)).2 (h1 b hb), h2⟩

theorem endpoints_injective (L K : List Interval)
    (hl : L.map Interval.l = K.map Interval.l)
    (hr : L.map Interval.r = K.map Interval.r) : L = K := by
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons a K => simp at hl
  | cons a L ih =>
    cases K with
    | nil => simp at hl
    | cons b K =>
      simp only [List.map_cons,List.cons.injEq] at hl hr
      obtain ⟨el,hl⟩ := hl
      obtain ⟨er,hr⟩ := hr
      have et := ih K hl hr
      have eh : a = b := by
        cases a with
        | mk al ar av =>
          cases b with
          | mk bl br bv =>
            change al = bl at el
            change ar = br at er
            subst bl
            subst br
            rfl
      rw [eh,et]

end Intervals

/- Timed recognizer abstraction for finite effectivity operations.
   This does not postulate or prove computability of the supplied tests. -/
structure TimedRecognizer {A : Type u} (P : Pred A) where
  test : A → Nat → Bool
  soundComplete : ∀ a, P a ↔ ∃ t, test a t = true
  persistent : ∀ a t v, t ≤ v → test a t = true → test a v = true

def intersectRecognizer {A : Type u} {P Q : Pred A}
    (p : TimedRecognizer P) (q : TimedRecognizer Q) :
    TimedRecognizer (Meet P Q) where
  test := fun a t => p.test a t && q.test a t
  soundComplete := by
    intro a
    constructor
    · rintro ⟨hp,hq⟩
      obtain ⟨t,ht⟩ := (p.soundComplete a).1 hp
      obtain ⟨v,hv⟩ := (q.soundComplete a).1 hq
      refine ⟨max t v,?_⟩
      have ht' := p.persistent a t (max t v) (Nat.le_max_left _ _) ht
      have hv' := q.persistent a v (max t v) (Nat.le_max_right _ _) hv
      simp [ht',hv']
    · rintro ⟨t,ht⟩
      have hh : p.test a t = true ∧ q.test a t = true := by simpa using ht
      exact ⟨(p.soundComplete a).2 ⟨t,hh.1⟩, (q.soundComplete a).2 ⟨t,hh.2⟩⟩
  persistent := by
    intro a t v hle ht
    have hh : p.test a t = true ∧ q.test a t = true := by simpa using ht
    simp [p.persistent a t v hle hh.1,q.persistent a t v hle hh.2]

/- Ordinary finite-state sublemmas. The bounded-theory witnessing reversals
   require further actual encoding/internal induction and are not asserted. -/
section FiniteRuns
variable {X : Type u}

def iterate (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (iterate f n x)

theorem iterate_add (f : X → X) (i j : Nat) (x : X) :
    iterate f (i+j) x = iterate f j (iterate f i x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [iterate,ih]

theorem equal_state_delete (f : X → X) (x : X) (i j m : Nat)
    (_hij : i < j) (hjm : j ≤ m)
    (he : iterate f i x = iterate f j x) :
    iterate f (m-j+i) x = iterate f m x := by
  have h₁ : m-j+i = i+(m-j) := by omega
  have h₂ : m = j+(m-j) := by omega
  rw [h₁,iterate_add,he,← iterate_add,← h₂]

theorem finite_dfa_splice_contradiction (fzero fone : X → X)
    (x : X) (accept : X → Prop) (m i j : Nat)
    (hij : i < j) (hjm : j ≤ m)
    (collision : iterate fzero i x = iterate fzero j x)
    (correct : ∀ a b, a ≤ m → b ≤ m →
      (accept (iterate fone b (iterate fzero a x)) ↔ a = b)) : False := by
  have h1 := (correct m m (Nat.le_refl _) (Nat.le_refl _)).2 rfl
  have hsplice := equal_state_delete fzero x i j m hij hjm collision
  have hle : m-j+i ≤ m := by omega
  have hneq : m-j+i ≠ m := by omega
  apply hneq
  apply (correct (m-j+i) m hle (Nat.le_refl _)).1
  rw [hsplice]
  exact h1

def IsRun (step : X → Bool → X) (start : X) (word : Nat → Bool)
    (len : Nat) (r : Nat → X) : Prop :=
  r 0 = start ∧ ∀ t, t < len → r (t+1) = step (r t) (word t)

theorem supplied_run_unique (step : X → Bool → X) (start : X)
    (word : Nat → Bool) (len : Nat) (r s : Nat → X)
    (hr : IsRun step start word len r) (hs : IsRun step start word len s) :
    ∀ t, t ≤ len → r t = s t := by
  intro t
  induction t with
  | zero => intro _; exact hr.1.trans hs.1.symm
  | succ t ih =>
    intro ht
    have hlt : t < len := by omega
    have hh := ih (by omega)
    rw [hr.2 t hlt,hs.2 t hlt,hh]
end FiniteRuns

end ATGPaperIII

/- Kernel dependency audit; no project-specific axioms. -/
#print axioms ATGPaperIII.incl_refl
#print axioms ATGPaperIII.incl_trans
#print axioms ATGPaperIII.pred_ext
#print axioms ATGPaperIII.seed_mono
#print axioms ATGPaperIII.thy_mono
#print axioms ATGPaperIII.spectrum_extensive
#print axioms ATGPaperIII.spectrum_mono
#print axioms ATGPaperIII.thy_spectrum
#print axioms ATGPaperIII.spectrum_idempotent
#print axioms ATGPaperIII.theory_order_iff_seed_in_spectrum
#print axioms ATGPaperIII.theory_order_iff_spectrum
#print axioms ATGPaperIII.cut_order
#print axioms ATGPaperIII.finite_atomCompact
#print axioms ATGPaperIII.dominance_iff_upward
#print axioms ATGPaperIII.common_order
#print axioms ATGPaperIII.finite_common_order
#print axioms ATGPaperIII.common_union
#print axioms ATGPaperIII.upward_union
#print axioms ATGPaperIII.upward_max
#print axioms ATGPaperIII.finite_conjCompact
#print axioms ATGPaperIII.choose_bad_atoms
#print axioms ATGPaperIII.compact_presentation
#print axioms ATGPaperIII.common_clause_theorem
#print axioms ATGPaperIII.semantic_finite_join
#print axioms ATGPaperIII.finite_failure
#print axioms ATGPaperIII.semantic_arbitrary_join
#print axioms ATGPaperIII.finite_in_directed
#print axioms ATGPaperIII.directed_closure
#print axioms ATGPaperIII.Intervals.join_left
#print axioms ATGPaperIII.Intervals.join_right
#print axioms ATGPaperIII.Intervals.join_least
#print axioms ATGPaperIII.Intervals.crossed_iff
#print axioms ATGPaperIII.Intervals.endpoint_join
#print axioms ATGPaperIII.Intervals.profile_realized
#print axioms ATGPaperIII.Intervals.count_one
#print axioms ATGPaperIII.Intervals.count_two
#print axioms ATGPaperIII.Intervals.count_three
#print axioms ATGPaperIII.Intervals.count_four
#print axioms ATGPaperIII.Intervals.count_five
#print axioms ATGPaperIII.left_probe
#print axioms ATGPaperIII.right_probe
#print axioms ATGPaperIII.spectrum_fixed_meet
#print axioms ATGPaperIII.selected_order
#print axioms ATGPaperIII.selected_common_order
#print axioms ATGPaperIII.selected_common_membership
#print axioms ATGPaperIII.finite_tail_query
#print axioms ATGPaperIII.finite_query_continuity
#print axioms ATGPaperIII.listSet_append
#print axioms ATGPaperIII.listSet_pairMax
#print axioms ATGPaperIII.finite_normal_form
#print axioms ATGPaperIII.normalize_nonempty
#print axioms ATGPaperIII.Intervals.sorted_endpoints_iff_antichain
#print axioms ATGPaperIII.Intervals.endpoints_injective
#print axioms ATGPaperIII.iterate_add
#print axioms ATGPaperIII.equal_state_delete
#print axioms ATGPaperIII.finite_dfa_splice_contradiction
#print axioms ATGPaperIII.supplied_run_unique
#print axioms ATGPaperIII.intersectRecognizer
