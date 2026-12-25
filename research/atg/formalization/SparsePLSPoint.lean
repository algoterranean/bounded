import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

/-! Actual Bool-as-F2 addition XOR and multiplication AND. Pure homogeneous
gate rows are checked using only those operations. This is the ordinary
finite projective chart/PLS existence core, not the final bounded-arithmetic
model separation or the whole circuit-to-sparse occurrence compiler. -/
namespace ATG.SparsePLSPoint

def addF (a b : Bool) : Bool := a != b
def mulF (a b : Bool) : Bool := a && b
def sq (a : Bool) : Bool := mulF a a

theorem sq_eq (a : Bool) : sq a = a := by cases a <;> rfl

theorem addF_zero_iff (a b : Bool) : addF a b = false ↔ a=b := by
  cases a <;> cases b <;> decide

theorem chart_guard (x t : Bool) : addF (sq x) (mulF x t)=false ↔ (t=true ∨ x=false) := by
  cases x <;> cases t <;> decide

theorem same_anchor (a b : Bool) : addF (sq a) (sq b)=false ↔ a=b := by
  rw [sq_eq,sq_eq,addF_zero_iff]

inductive Gate
  | zero | one | copy (i : Nat) | neg (i : Nat) | xor (i j : Nat) | and (i j : Nat)
  deriving Repr

def read (xs : List Bool) (i : Nat) : Bool := xs.getD i false

/-- Affine gate operations with a literal chart anchor t. -/
def value (t : Bool) (xs : List Bool) : Gate → Bool
  | .zero => false
  | .one => t
  | .copy i => read xs i
  | .neg i => addF (read xs i) t
  | .xor i j => addF (read xs i) (read xs j)
  | .and i j => mulF (read xs i) (read xs j)

/-- Actual homogeneous degree-two row, evaluated by F₂ operations. -/
def residual (t : Bool) (xs : List Bool) (z : Bool) : Gate → Bool
  | .zero => sq z
  | .one => addF (sq z) (sq t)
  | .copy i => addF (sq z) (sq (read xs i))
  | .neg i => addF (addF (sq z) (sq (read xs i))) (sq t)
  | .xor i j => addF (addF (sq z) (sq (read xs i))) (sq (read xs j))
  | .and i j => addF (sq z) (mulF (read xs i) (read xs j))

theorem row_iff (t : Bool) (xs : List Bool) (z : Bool) (g : Gate) :
    residual t xs z g=false ↔ z=value t xs g := by
  cases g with
  | zero => simp [residual,value,sq_eq]
  | one => simp [residual,value,sq_eq,addF_zero_iff]
  | copy i => simp [residual,value,sq_eq,addF_zero_iff]
  | neg i =>
    cases h : read xs i <;> cases t <;> cases z <;>
      simp [residual,value,h,addF,sq,mulF]
  | xor i j =>
    cases h : read xs i <;> cases h' : read xs j <;> cases z <;>
      simp [residual,value,h,h',addF,sq,mulF]
  | and i j =>
    unfold residual value
    rw [sq_eq,addF_zero_iff]

/-- Supplied complete gate-word list checked against each genuine local row,
not by an assumed deterministic evaluation. -/
def rows (t : Bool) (xs : List Bool) : List Gate → List Bool → Prop
  | [], [] => True
  | g::gs, z::zs => residual t xs z g=false ∧ rows t (xs++[z]) gs zs
  | _,_ => False

def compute (t : Bool) (xs : List Bool) : List Gate → List Bool
  | [] => []
  | g::gs => let z := value t xs g; z :: compute t (xs++[z]) gs

theorem rows_iff_compute (t : Bool) (xs : List Bool) (gs : List Gate) (zs : List Bool) :
    rows t xs gs zs ↔ zs=compute t xs gs := by
  induction gs generalizing xs zs with
  | nil => cases zs <;> simp [rows,compute]
  | cons g gs ih =>
    cases zs with
    | nil => simp [rows,compute]
    | cons z zs =>
      constructor
      · rintro ⟨h,ht⟩
        have hz := (row_iff t xs z g).mp h
        subst z
        have hz := (ih (xs++[value t xs g]) zs).mp ht
        simp [compute,hz]
      · intro he
        simp only [compute,List.cons.injEq] at he
        rcases he with ⟨rfl,ht⟩
        exact ⟨(row_iff t xs _ g).mpr rfl,(ih _ _).mpr ht⟩

theorem compute_length (t : Bool) (xs : List Bool) (gs : List Gate) :
    (compute t xs gs).length=gs.length := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih => simp [compute,ih]

theorem read_zero (xs : List Bool) (h : ∀ x∈xs,x=false) (i : Nat) :
    read xs i=false := by
  unfold read
  rw [List.getD]
  by_cases hi : i<xs.length
  · rw [List.getElem?_eq_getElem hi]
    exact h (xs[i]) (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)];rfl

theorem gate_zero (xs : List Bool) (h : ∀ x∈xs,x=false) (g : Gate) :
    value false xs g=false := by
  cases g <;> simp [value, read_zero xs h, addF, mulF]

theorem compute_zero (xs : List Bool) (h : ∀ x∈xs,x=false) (gs : List Gate) :
    ∀ z∈compute false xs gs,z=false := by
  induction gs generalizing xs with
  | nil => simp [compute]
  | cons g gs ih =>
    have hv := gate_zero xs h g
    simp only [compute,hv,List.mem_cons]
    intro z hz
    rcases hz with rfl | hz
    · rfl
    · apply ih (xs++[false]) ?_ z hz
      intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · exact h y hy
      · simpa using hy

/-- Nonzero projected chart vector includes root t, input bits, and complete
gate history. Equal anchor tree leaf bits may be read as t by same_anchor.
No additional chart guard on the internal gate variables is required. -/
theorem nonzero_chart (t : Bool) (xs ys : List Bool) (gs : List Gate)
    (hguard : ∀ x∈xs, addF (sq x) (mulF x t)=false)
    (hrows : rows t xs gs ys)
    (hpoint : t=true ∨ (∃ x∈xs,x=true) ∨ (∃ y∈ys,y=true)) :
    t=true := by
  by_contra ht
  have htf : t=false := by cases t <;> simp_all
  subst t
  have hx : ∀ x∈xs,x=false := by
    intro x hm
    exact ((chart_guard x false).mp (hguard x hm)).resolve_left (by decide)
  have hy : ∀ y∈ys,y=false := by
    rw [(rows_iff_compute false xs gs ys).mp hrows]
    exact compute_zero xs hx gs
  rcases hpoint with h|⟨x,hxm,hxt⟩|⟨y,hym,hyt⟩
  · contradiction
  · rw [hx x hxm] at hxt; contradiction
  · rw [hy y hym] at hyt; contradiction

/-- No semantic improving-map premise: normalize arbitrary finite map
using a true unsigned cost comparison. -/
def normalized {α : Type*} (N : α → α) (C : α → Nat) (x : α) : α :=
  if C (N x)<C x then N x else x

theorem normalized_fixed_iff {α : Type*} (N : α → α) (C : α → Nat) (x : α) :
    normalized N C x=x ↔ C x≤C (N x) := by
  unfold normalized
  by_cases h : C (N x)<C x
  · rw [if_pos h]
    constructor
    · intro he; rw [he] at h; omega
    · intro h'; omega
  · rw [if_neg h]
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem normalized_improves {α : Type*} (N : α → α) (C : α → Nat) (x : α)
    (h : normalized N C x≠x) : C (normalized N C x)<C x := by
  unfold normalized at *
  by_cases hc : C (N x)<C x
  · simp [hc]
  · exfalso; exact h (if_neg hc)

theorem finite_fixed_exists {α : Type*} [Fintype α] [Nonempty α]
    (N : α → α) (C : α → Nat) : ∃ x, normalized N C x=x := by
  classical
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image (Finset.univ : Finset α) C Finset.univ_nonempty
  exact ⟨x,(normalized_fixed_iff N C x).mpr (hx (N x) (Finset.mem_univ _))⟩


def outputWord (xs ys : List Bool) (os : List Nat) : List Bool :=
  os.map (read (xs++ys))

def ProjectiveRows (xs : List Bool) (gs : List Gate) (os : List Nat)
    (t : Bool) (ys : List Bool) : Prop :=
  (∀ x∈xs, addF (sq x) (mulF x t)=false) ∧ rows t xs gs ys ∧
  outputWord xs ys os=xs ∧
  (t=true ∨ (∃ x∈xs,x=true) ∨ (∃ y∈ys,y=true))

/-- Whole homogeneous chart+gate+fixed-output relation is exactly the
actual fixed-point equality, on every supplied finite input word. -/
theorem projective_iff (xs : List Bool) (gs : List Gate) (os : List Nat) :
    (∃ t ys, ProjectiveRows xs gs os t ys) ↔
    outputWord xs (compute true xs gs) os=xs := by
  constructor
  · rintro ⟨t,ys,hg,hr,ho,hn⟩
    have ht := nonzero_chart t xs ys gs hg hr hn
    subst t
    rw [(rows_iff_compute true xs gs ys).mp hr] at ho
    exact ho
  · intro ho
    refine ⟨true,compute true xs gs,?_,(rows_iff_compute true xs gs _).mpr rfl,ho,Or.inl rfl⟩
    intro x hx
    exact (chart_guard x true).mpr (Or.inl rfl)

/-- If a literal actual gate program computes the normalized map, the
finite potential minimum gives a genuine pure projective-chart point.
The displayed compiler correspondence is an ordinary explicit premise. -/
theorem normalized_point_exists (n : Nat) (N : (Fin n→Bool) → Fin n→Bool)
    (C : (Fin n→Bool) → Nat) (gs : List Gate) (os : List Nat)
    (hcompile : ∀ x : Fin n→Bool,
      outputWord (List.ofFn x) (compute true (List.ofFn x) gs) os =
        List.ofFn (normalized N C x)) :
    ∃ x : Fin n→Bool, ∃ t ys, ProjectiveRows (List.ofFn x) gs os t ys := by
  obtain ⟨x,hx⟩ := finite_fixed_exists N C
  refine ⟨x,(projective_iff _ gs os).mpr ?_⟩
  rw [hcompile x,hx]

#print axioms projective_iff
#print axioms normalized_point_exists
#print axioms sq_eq
#print axioms addF_zero_iff
#print axioms chart_guard
#print axioms same_anchor
#print axioms row_iff
#print axioms rows_iff_compute
#print axioms compute_length
#print axioms read_zero
#print axioms gate_zero
#print axioms compute_zero
#print axioms nonzero_chart
#print axioms normalized_fixed_iff
#print axioms normalized_improves
#print axioms finite_fixed_exists
end ATG.SparsePLSPoint
