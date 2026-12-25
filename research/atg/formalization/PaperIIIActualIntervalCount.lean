import PaperIIIEndpointAntichain
import PaperIII

namespace ATG.PaperIIICatalan
open ATGPaperIII
open ATGPaperIII.Intervals

def zipIntervals : (L R : List Nat) → List.Forall₂ (· ≤ ·) L R → List Interval
  | [], [], _ => []
  | l::L, r::R, h =>
    ⟨l,r,(List.forall₂_cons.mp h).1⟩ :: zipIntervals L R (List.forall₂_cons.mp h).2

theorem zip_left (L R : List Nat) (h : List.Forall₂ (· ≤ ·) L R) :
    (zipIntervals L R h).map Interval.l = L := by
  induction h with
  | nil => rfl
  | cons h₁ h₂ ih => simp [zipIntervals,ih]

theorem zip_right (L R : List Nat) (h : List.Forall₂ (· ≤ ·) L R) :
    (zipIntervals L R h).map Interval.r = R := by
  induction h with
  | nil => rfl
  | cons h₁ h₂ ih => simp [zipIntervals,ih]

theorem intervals_match (xs : List Interval) :
    List.Forall₂ (· ≤ ·) (xs.map Interval.l) (xs.map Interval.r) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons x xs ih => exact List.Forall₂.cons x.valid ih

def OrderedAntichain (n : Nat) := {xs : List Interval //
    xs ≠ [] ∧ xs.Pairwise (fun u v => u.l < v.l) ∧
    xs.Pairwise (fun u v => ¬ Below u v ∧ ¬ Below v u) ∧
    ∀ u ∈ xs, u.r < n}

def toIntervals (n : Nat) (x : NonemptyEndpoints n) : OrderedAntichain n :=
  ⟨zipIntervals x.val.L x.val.R x.val.matchLR, by
    have hL := zip_left _ _ x.val.matchLR
    have hR := zip_right _ _ x.val.matchLR
    have hsortL : (zipIntervals x.val.L x.val.R x.val.matchLR).Pairwise (fun u v => u.l < v.l) := by
      rw [← List.pairwise_map, hL]
      exact x.val.Lsort
    refine ⟨?_,hsortL,?_,?_⟩
    · intro h
      rw [h] at hL
      exact x.property hL.symm
    · apply (sorted_endpoints_iff_antichain _ hsortL).2
      rw [← List.pairwise_map,hR]
      exact x.val.Rsort
    · intro u hu
      apply x.val.Rbound
      rw [← hR]
      exact List.mem_map_of_mem hu⟩

def fromIntervals (n : Nat) (x : OrderedAntichain n) : NonemptyEndpoints n :=
  ⟨⟨x.val.map Interval.l,x.val.map Interval.r,
    List.pairwise_map.mpr x.property.2.1,
    List.pairwise_map.mpr ((sorted_endpoints_iff_antichain _ x.property.2.1).1 x.property.2.2.1),
    by
      intro l hl
      rcases List.mem_map.mp hl with ⟨u,hu,rfl⟩
      exact lt_of_le_of_lt u.valid (x.property.2.2.2 u hu),
    by
      intro r hr
      rcases List.mem_map.mp hr with ⟨u,hu,rfl⟩
      exact x.property.2.2.2 u hu,
    intervals_match x.val⟩, by simpa using x.property.1⟩

def intervalsEquiv (n : Nat) : NonemptyEndpoints n ≃ OrderedAntichain n where
  toFun := toIntervals n
  invFun := fromIntervals n
  left_inv x := by
    apply Subtype.ext
    apply Endpoints.ext'
    · exact zip_left _ _ x.val.matchLR
    · exact zip_right _ _ x.val.matchLR
  right_inv x := by
    apply Subtype.ext
    exact endpoints_injective _ _ (zip_left _ _ _) (zip_right _ _ _)

noncomputable instance (n : Nat) : Fintype (OrderedAntichain n) :=
  Fintype.ofEquiv (NonemptyEndpoints n) (intervalsEquiv n)

theorem card_interval_antichains (n : Nat) :
    Fintype.card (OrderedAntichain n) = catalan (n+1)-1 := by
  rw [← Fintype.card_congr (intervalsEquiv n),card_sorted_endpoint_antichains]

theorem below_antisymm (u v : Interval) (h : Below u v) (h' : Below v u) : u=v := by
  cases u; cases v; simp [Below] at h h'; congr <;> omega

theorem antichain_members_eq {xs : List Interval}
    (h : xs.Pairwise (fun u v => ¬ Below u v ∧ ¬ Below v u))
    {u v : Interval} (hu : u∈xs) (hv : v∈xs) (hle : Below u v) : u=v := by
  induction xs with
  | nil => simp at hu
  | cons a xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hu with e|huTail
    · subst u
      rcases List.mem_cons.1 hv with e|hvTail
      · exact e.symm
      · exact False.elim ((h.1 v hvTail).1 hle)
    · rcases List.mem_cons.1 hv with e|hvTail
      · subst v
        exact False.elim ((h.1 u huTail).2 hle)
      · exact ih h.2 huTail hvTail

theorem antichain_list_ext {n : Nat} (x y : OrderedAntichain n)
    (hm : ∀ u : Interval, u∈x.val ↔ u∈y.val) : x=y := by
  apply Subtype.ext
  apply endpoints_injective
  · apply (List.pairwise_map.mpr x.property.2.1).eq_of_mem_iff
      (List.pairwise_map.mpr y.property.2.1)
    intro a
    simp only [List.mem_map]
    constructor <;> rintro ⟨u,hu,rfl⟩
    · exact ⟨u,(hm u).1 hu,rfl⟩
    · exact ⟨u,(hm u).2 hu,rfl⟩
  · have hx := (sorted_endpoints_iff_antichain _ x.property.2.1).1 x.property.2.2.1
    have hy := (sorted_endpoints_iff_antichain _ y.property.2.1).1 y.property.2.2.1
    apply (List.pairwise_map.mpr hx).eq_of_mem_iff (List.pairwise_map.mpr hy)
    intro a
    simp only [List.mem_map]
    constructor <;> rintro ⟨u,hu,rfl⟩
    · exact ⟨u,(hm u).1 hu,rfl⟩
    · exact ⟨u,(hm u).2 hu,rfl⟩

/- Exact theorem-count step conditional on the manuscript's PointTheory native
   separating-atoms and joint-omission interface. No scope extension of it. -/
variable {A S : Type} (T : PointTheory Interval A S)
variable (horder : ∀ u v, T.le u v ↔ Below u v)

def actualMeet {n : Nat} (x : OrderedAntichain n) : Pred S :=
  common T (listSet x.val)

theorem actualMeet_injective (horder : ∀ u v, T.le u v ↔ Below u v) (n : Nat) :
    Function.Injective (actualMeet T (n:=n)) := by
  intro x y he
  have hxy : Incl (actualMeet T x) (actualMeet T y) := by rw [he]; exact incl_refl _
  have hyx : Incl (actualMeet T y) (actualMeet T x) := by rw [he]; exact incl_refl _
  have h₁ := (finite_common_order T x.val y.val x.property.1).1 hxy
  have h₂ := (finite_common_order T y.val x.val y.property.1).1 hyx
  have step : ∀ (i j : OrderedAntichain n),
      Incl (upward T (listSet i.val)) (upward T (listSet j.val)) →
      Incl (upward T (listSet j.val)) (upward T (listSet i.val)) →
      ∀ u, u∈i.val → u∈j.val := by
    intro i j hij hji u hu
    obtain ⟨v,hv,hvu⟩ := hij ⟨u,hu,T.refl u⟩
    obtain ⟨w,hw,hwv⟩ := hji ⟨v,hv,T.refl v⟩
    have hwu := (horder w u).1 (T.trans hwv hvu)
    have e := antichain_members_eq i.property.2.2.1 hw hu hwu
    subst w
    have e' := below_antisymm u v ((horder u v).1 hwv) ((horder v u).1 hvu)
    rwa [e']
  apply antichain_list_ext
  intro u
  exact ⟨step x y h₂ h₁ u,step y x h₁ h₂ u⟩

noncomputable def characterizedMeets (n : Nat) : Set (Pred S) :=
  Set.range (actualMeet T (n:=n))

noncomputable instance (n : Nat) : Fintype (characterizedMeets T n) :=
  by
    let f : OrderedAntichain n → characterizedMeets T n := fun x => ⟨actualMeet T x,⟨x,rfl⟩⟩
    letI : Finite (characterizedMeets T n) := Finite.of_surjective f (by
      intro y
      obtain ⟨x,hx⟩ := y.property
      exact ⟨x,Subtype.ext hx⟩)
    exact Fintype.ofFinite _

theorem cardinality_actual_meets (horder : ∀ u v, T.le u v ↔ Below u v) (n : Nat) :
    Fintype.card (characterizedMeets T n) = catalan (n+1)-1 := by
  let equiv : OrderedAntichain n ≃ characterizedMeets T n :=
    Equiv.ofInjective (actualMeet T (n:=n)) (actualMeet_injective T horder n)
  exact (Fintype.card_congr equiv).symm.trans (card_interval_antichains n)

#print axioms card_interval_antichains
#print axioms actualMeet_injective
#print axioms cardinality_actual_meets
end ATG.PaperIIICatalan
