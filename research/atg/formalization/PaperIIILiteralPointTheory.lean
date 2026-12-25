import PaperIIILiteralLatticeCard

namespace ATG.PaperIIICatalan
open ATGPaperIII
open ATGPaperIII.Intervals
open ATG.TwoSorted
open FullFormula

variable {A : Type} (base : Theory) (grant : A → FullFormula) (h : Interval → A → Prop)

def literalSeed (u : Interval) : Theory :=
  fun p => base p ∨ ∃ a, h u a ∧ grant a = p

def literalClosed (u : Interval) : Theory :=
  fun p => ShiftStable p ∧ Derives (literalSeed base grant h u) [] p

theorem literalClosed_closed (u : Interval) : ClosedDeductive (literalClosed base grant h u) := by
  refine ⟨fun _ hp => hp.1,?_⟩
  intro p hp hd
  exact ⟨hp,derives_replace (fun _ hh => hh.2) hd⟩

def disjunction : List FullFormula → FullFormula
  | [] => .falsum
  | a::as => .or a (disjunction as)

theorem disjunction_stable (L : List FullFormula) (hs : ∀ p∈L,ShiftStable p) :
    ShiftStable (disjunction L) := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    exact or_stable (hs a (by simp)) (ih (fun p hp => hs p (List.mem_cons_of_mem _ hp)))

theorem disjunction_insert {T : Theory} {Γ : List FullFormula} (L : List FullFormula)
    {p : FullFormula} (hp : p∈L) (hd : Derives T Γ p) :
    Derives T Γ (disjunction L) := by
  induction L with
  | nil => simp at hp
  | cons a as ih =>
    rcases List.mem_cons.1 hp with rfl|ht
    · exact .orIL hd
    · exact .orIR (ih ht)

theorem disjunction_holds (M : Model) (n : NEnv M) (s : SEnv M) (L : List FullFormula) :
    Holds M n s (disjunction L) ↔ ∃ p∈L,Holds M n s p := by
  induction L with
  | nil => simp [disjunction,Holds]
  | cons a as ih =>
    simp only [disjunction,Holds,ih,List.mem_cons]
    constructor
    · rintro (ha|⟨p,hp,ht⟩)
      · exact ⟨a,Or.inl rfl,ha⟩
      · exact ⟨p,Or.inr hp,ht⟩
    · rintro ⟨p,(rfl|hp),ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨p,hp,ht⟩

def NativeOmission : Prop :=
  ∀ u (L : List A), L≠[] → (∀ a∈L, ¬ h u a) →
    ∃ (M : Model.{0,0}) (n : NEnv M) (s : SEnv M),
      Satisfies M (literalSeed base grant h u) ∧ ∀ a∈L, ¬ Holds M n s (grant a)

theorem literal_clause_exact (hstable : ∀ a, ShiftStable (grant a))
    (homit : NativeOmission base grant h) (u : Interval) (L : List A) (hne : L≠[]) :
    literalClosed base grant h u (disjunction (L.map grant)) ↔ ∃ a∈L,h u a := by
  classical
  constructor
  · rintro ⟨_,hd⟩
    by_contra hbad
    have hn : ∀ a∈L, ¬ h u a := fun a ha hh => hbad ⟨a,ha,hh⟩
    obtain ⟨M,n,s,hm,hfail⟩ := homit u L hne hn
    have hs := sound hd M hm n s (by simp [ContextHolds])
    obtain ⟨p,hp,ht⟩ := (disjunction_holds M n s _).1 hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hp
    exact hfail a ha ht
  · rintro ⟨a,ha,hh⟩
    refine ⟨disjunction_stable _ (by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hp
      exact hstable a),?_⟩
    exact disjunction_insert _ (List.mem_map_of_mem ha) (.axiomOf (Or.inr ⟨a,hh,rfl⟩))

theorem literalClosed_mono (hm : ∀ u v, Below u v → ∀ a, h u a → h v a)
    {u v : Interval} (huv : Below u v) : Incl (literalClosed base grant h u) (literalClosed base grant h v) := by
  intro p hp
  refine ⟨hp.1,derives_mono ?_ hp.2⟩
  rintro p (hb|⟨a,ha,rfl⟩)
  · exact Or.inl hb
  · exact Or.inr ⟨a,hm u v huv a ha,rfl⟩

def literalPoints (hstable : ∀ a, ShiftStable (grant a))
    (hm : ∀ u v, Below u v → ∀ a, h u a → h v a)
    (hsep : ∀ u v, ¬ Below u v → ∃ a,h u a ∧ ¬h v a)
    (homit : NativeOmission base grant h) : PointTheory Interval A FullFormula where
  le := Below
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := fun {u v w} => below_trans u v w
  T := literalClosed base grant h
  monotone := literalClosed_mono base grant h hm
  atom := h
  clause L := disjunction (L.map grant)
  clauseExact := literal_clause_exact base grant h hstable homit
  separates := hsep

theorem literal_point_join (hbase : ∀ p, base p → ShiftStable p)
    (hstable : ∀ a, ShiftStable (grant a))
    (hunion : ∀ u v a, h (join u v) a ↔ h u a ∨ h v a)
    (u v : Interval) :
    StableJoin (literalClosed base grant h u) (literalClosed base grant h v) =
      literalClosed base grant h (join u v) := by
  funext p
  apply propext
  constructor
  · rintro ⟨hs,hd⟩
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro q (hq|hq)
    · apply derives_mono _ hq.2
      rintro r (hb|⟨a,ha,rfl⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨a,(hunion u v a).2 (Or.inl ha),rfl⟩
    · apply derives_mono _ hq.2
      rintro r (hb|⟨a,ha,rfl⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨a,(hunion u v a).2 (Or.inr ha),rfl⟩
  · rintro ⟨hs,hd⟩
    refine ⟨hs,derives_replace ?_ hd⟩
    rintro q (hb|⟨a,ha,rfl⟩)
    · exact .axiomOf (Or.inl ⟨hbase q hb,.axiomOf (Or.inl hb)⟩)
    · rcases (hunion u v a).1 ha with hu|hv
      · exact .axiomOf (Or.inl ⟨hstable a,.axiomOf (Or.inr ⟨a,hu,rfl⟩)⟩)
      · exact .axiomOf (Or.inr ⟨hstable a,.axiomOf (Or.inr ⟨a,hv,rfl⟩)⟩)

/-- Exact conditional Catalan theorem for literal deductive closure of actual
    two-sorted sentence theories. Only resource-atom monotonicity, separation,
    union, and joint model omission remain as mathematical input. -/
noncomputable def resourceFintype
    (hbase : ∀ p, base p → ShiftStable p)
    (hstable : ∀ a, ShiftStable (grant a))
    (hm : ∀ u v, Below u v → ∀ a, h u a → h v a)
    (hsep : ∀ u v, ¬ Below u v → ∃ a,h u a ∧ ¬h v a)
    (homit : NativeOmission base grant h)
    (hunion : ∀ u v a, h (join u v) a ↔ h u a ∨ h v a) (n : Nat) :
    Fintype (Set.range (eval (literalPoints base grant h hstable hm hsep homit) StableJoin (n:=n))) :=
  literalFintype _ (fun _ _ => Iff.rfl) (literalClosed_closed base grant h)
    (literal_point_join base grant h hbase hstable hunion) n

theorem native_resource_Catalan
    (hbase : ∀ p, base p → ShiftStable p)
    (hstable : ∀ a, ShiftStable (grant a))
    (hm : ∀ u v, Below u v → ∀ a, h u a → h v a)
    (hsep : ∀ u v, ¬ Below u v → ∃ a,h u a ∧ ¬h v a)
    (homit : NativeOmission base grant h)
    (hunion : ∀ u v a, h (join u v) a ↔ h u a ∨ h v a) (n : Nat) :
    @Fintype.card _ (resourceFintype base grant h hbase hstable hm hsep homit hunion n) =
      catalan (n+1)-1 :=
  literal_generated_Catalan _ (fun _ _ => Iff.rfl) (literalClosed_closed base grant h)
    (literal_point_join base grant h hbase hstable hunion) n

#print axioms literal_clause_exact
#print axioms literal_point_join
#print axioms native_resource_Catalan
end ATG.PaperIIICatalan
