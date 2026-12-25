import BilinearPath
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! PI987: actual homogeneous P¹ binary rows, rank-two projective transfers,
quadratic monodromy, and singular edge elimination. The graph decomposition
and common quadratic finite-field extension are separated from this kernel. -/
namespace ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
variable {K : Type*} [Field K]

structure Mat (K : Type*) where
  a : K
  b : K
  c : K
  d : K

def det (m : Mat K) : K := m.a*m.d-m.b*m.c

def first (m : Mat K) (x : Line K) : K := m.a*x.u+m.b*x.v

def second (m : Mat K) (x : Line K) : K := m.c*x.u+m.d*x.v

def identity : Mat K := ⟨1,0,0,1⟩

def product (m n : Mat K) : Mat K :=
  ⟨m.a*n.a+m.b*n.c, m.a*n.b+m.b*n.d,
   m.c*n.a+m.d*n.c, m.c*n.b+m.d*n.d⟩

theorem det_product (m n : Mat K) :
    det (product m n) = det m * det n := by
  unfold det product
  ring

theorem apply_nonzero (m : Mat K) (x : Line K) (hm : det m ≠ 0) :
    first m x ≠ 0 ∨ second m x ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨h1,h2⟩ := h
  have hu : det m * x.u = 0 := by
    calc
      det m * x.u = m.d*first m x - m.b*second m x := by unfold det first second; ring
      _ = 0 := by rw [h1,h2]; ring
  have hv : det m * x.v = 0 := by
    calc
      det m * x.v = m.a*second m x - m.c*first m x := by unfold det first second; ring
      _ = 0 := by rw [h1,h2]; ring
  exact x.nonzero.elim
    (fun hx => hx ((mul_eq_zero.mp hu).resolve_left hm))
    (fun hx => hx ((mul_eq_zero.mp hv).resolve_left hm))

def act (m : Mat K) (x : Line K) (hm : det m ≠ 0) : Line K :=
  ⟨first m x,second m x,apply_nonzero m x hm⟩

def proportional (x y : Line K) : Prop := x.u*y.v = x.v*y.u

def row (m : Mat K) (x y : Line K) : Prop :=
  (m.a*x.u+m.c*x.v)*y.u+(m.b*x.u+m.d*x.v)*y.v = 0

def transfer (m : Mat K) : Mat K :=
  ⟨-m.b,-m.d,m.a,m.c⟩

theorem det_transfer (m : Mat K) : det (transfer m) = det m := by
  unfold det transfer
  ring

theorem row_transfer (m : Mat K) (x y : Line K) (hm : det m ≠ 0) :
    row m x y ↔ proportional (act (transfer m) x (by rwa [det_transfer])) y := by
  unfold row proportional act first second transfer
  dsimp only
  constructor <;> intro h
  · linear_combination -h
  · linear_combination -h

theorem transfer_solves (m : Mat K) (x : Line K) (hm : det m ≠ 0) :
    row m x (act (transfer m) x (by rwa [det_transfer])) := by
  unfold row act first second transfer
  ring

/-- A homogeneous bilinear row always extends either given endpoint. -/
theorem extend_row (m : Mat K) (x : Line K) : ∃ y : Line K, row m x y := by
  let A := m.a*x.u+m.c*x.v
  let B := m.b*x.u+m.d*x.v
  by_cases ha : A=0
  · exact ⟨⟨1,0,Or.inl one_ne_zero⟩,by change A*1+B*0=0; simp [ha]⟩
  · exact ⟨⟨-B,A,Or.inr ha⟩,by change A*(-B)+B*A=0; ring⟩

/-- Singular row has a neutral left endpoint, independent of its right endpoint. -/
theorem singular_row (m : Mat K) (hm : det m = 0) :
    ∃ x : Line K, ∀ y : Line K, row m x y := by
  by_cases h1 : m.a ≠ 0
  · refine ⟨⟨-m.c,m.a,Or.inr h1⟩,?_⟩
    intro y
    unfold row
    dsimp only
    have h' : m.a*m.d-m.b*m.c = 0 := hm
    linear_combination y.v*h'
  · have ha : m.a=0 := not_not.mp h1
    by_cases h2 : m.c ≠ 0
    · have hb : m.b=0 := by
        have h' : m.b*m.c=0 := by simpa [det,ha] using hm
        exact (mul_eq_zero.mp h').resolve_right h2
      exact ⟨⟨1,0,Or.inl one_ne_zero⟩,fun y => by simp [row,ha,hb]⟩
    · have hc : m.c=0 := not_not.mp h2
      by_cases h3 : m.b ≠ 0
      · exact ⟨⟨-m.d,m.b,Or.inr h3⟩,fun y => by unfold row; rw [ha,hc]; ring⟩
      · have hb : m.b=0 := not_not.mp h3
        exact ⟨⟨1,0,Or.inl one_ne_zero⟩,fun y => by simp [row,ha,hb]⟩

theorem act_composes (m n : Mat K) (hm : det m ≠ 0) (hn : det n ≠ 0)
    (x : Line K) :
    act (product m n) x (by rw [det_product]; exact mul_ne_zero hm hn)
      = act m (act n x hn) hm := by
  unfold act first second product
  congr 1 <;> ring

/-- The monodromy fixed-point condition is literally a binary quadratic. -/
theorem fixed_quadratic (m : Mat K) (x : Line K) (hm : det m ≠ 0) :
    proportional (act m x hm) x ↔
      m.c*x.u^2+(m.d-m.a)*x.u*x.v-m.b*x.v^2 = 0 := by
  unfold proportional act first second
  dsimp only
  constructor <;> intro h
  · linear_combination -h
  · linear_combination -h

/-- Split-field affine root or a homogeneous infinity root. -/
theorem fixed_of_quadratic_root (m : Mat K) (hm : det m ≠ 0)
    (hq : m.c ≠ 0 → ∃ r : K, m.c*r^2+(m.d-m.a)*r-m.b=0) :
    ∃ x : Line K, proportional (act m x hm) x := by
  by_cases hc : m.c=0
  · refine ⟨⟨1,0,Or.inl one_ne_zero⟩,(fixed_quadratic m _ hm).mpr ?_⟩
    simp [hc]
  · obtain ⟨r,hr⟩ := hq hc
    refine ⟨⟨r,1,Or.inr one_ne_zero⟩,(fixed_quadratic m _ hm).mpr ?_⟩
    simpa [sub_eq_add_neg] using hr


def transpose (m : Mat K) : Mat K := ⟨m.a,m.c,m.b,m.d⟩

theorem det_transpose (m : Mat K) : det (transpose m) = det m := by
  unfold transpose det
  ring

theorem row_transpose (m : Mat K) (x y : Line K) :
    row (transpose m) y x ↔ row m x y := by
  unfold row transpose
  dsimp only
  constructor <;> intro h <;> linear_combination h

/-- Actual path of equations, with exact homogeneous endpoint representatives. -/
def Rows : List (Mat K) → Line K → Line K → Prop
  | [], x,y => x=y
  | m::ms,x,y => ∃ z, row m x z ∧ Rows ms z y

theorem rows_extend (ms : List (Mat K)) (x : Line K) :
    ∃ y, Rows ms x y := by
  induction ms generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons m ms ih =>
    obtain ⟨z,hz⟩ := extend_row m x
    obtain ⟨y,hy⟩ := ih z
    exact ⟨y,z,hz,hy⟩

/-- A cycle with a singular closing edge: choose its neutral endpoint,
then extend the entire remaining path, irrespective of the endpoint obtained. -/
theorem singular_cycle (ms : List (Mat K)) (m : Mat K) (hm : det m=0) :
    ∃ x y : Line K, Rows ms x y ∧ row m y x := by
  obtain ⟨x,hx⟩ := singular_row (transpose m) (by rwa [det_transpose])
  obtain ⟨y,hy⟩ := rows_extend ms x
  exact ⟨x,y,hy,(row_transpose m y x).mp (hx y)⟩

def monodromy : List (Mat K) → Mat K
  | [] => identity
  | m::ms => product (monodromy ms) (transfer m)

theorem monodromy_nonsingular (ms : List (Mat K))
    (h : ∀ m∈ms, det m ≠ 0) : det (monodromy ms) ≠ 0 := by
  induction ms with
  | nil => simp [monodromy,identity,det]
  | cons m ms ih =>
    rw [monodromy,det_product,det_transfer]
    exact mul_ne_zero (ih (fun r hr => h r (by simp [hr]))) (h m (by simp))

theorem rows_monodromy (ms : List (Mat K))
    (h : ∀ m∈ms, det m ≠ 0) (x : Line K) :
    Rows ms x (act (monodromy ms) x (monodromy_nonsingular ms h)) := by
  induction ms generalizing x with
  | nil =>
    change x=act identity x _
    cases x
    simp [act,identity,first,second]
  | cons m ms ih =>
    have hm : det m≠0 := h m (by simp)
    have ht : det (transfer m)≠0 := by rwa [det_transfer]
    have hms : ∀ r∈ms, det r≠0 := fun r hr => h r (by simp [hr])
    let z := act (transfer m) x ht
    change ∃ z, row m x z ∧ Rows ms z (act (product (monodromy ms) (transfer m)) x _)
    refine ⟨z,transfer_solves m x hm,?_⟩
    rw [act_composes]
    exact ih hms z

/-- Collinear projective representatives are proportional by a nonzero scalar. -/
theorem collinear_scale (x y : Line K) (h : proportional x y) :
    ∃ t : K, t≠0 ∧ y.u=t*x.u ∧ y.v=t*x.v := by
  by_cases hx : x.u=0
  · have hv : x.v≠0 := x.nonzero.resolve_left (by simp [hx])
    have hy : y.u=0 := by
      have hz : x.v*y.u=0 := by simpa [proportional,hx] using h.symm
      exact (mul_eq_zero.mp hz).resolve_left hv
    have hyv : y.v≠0 := y.nonzero.resolve_left (by simp [hy])
    refine ⟨y.v/x.v,div_ne_zero hyv hv,by simp [hy,hx],?_⟩
    field_simp
  · have hu : y.u≠0 := by
      intro hy
      have hz : x.u*y.v=0 := by simpa [proportional,hy] using h
      exact y.nonzero.elim (fun h => h hy) (fun h => h ((mul_eq_zero.mp hz).resolve_left hx))
    refine ⟨y.u/x.u,div_ne_zero hu hx,?_,?_⟩
    · field_simp
    · field_simp
      unfold proportional at h
      linear_combination h

theorem row_replace_right (m : Mat K) (x y z : Line K)
    (hrow : row m x y) (h : proportional y z) : row m x z := by
  obtain ⟨t,_,hu,hv⟩ := collinear_scale y z h
  unfold row at *
  rw [hu,hv]
  linear_combination t*hrow

theorem product_assoc (m n r : Mat K) :
    product (product m n) r = product m (product n r) := by
  unfold product
  congr 1 <;> ring

theorem monodromy_snoc (ms : List (Mat K)) (m : Mat K) :
    monodromy (ms++[m]) = product (transfer m) (monodromy ms) := by
  induction ms with
  | nil => cases m; simp [monodromy,product,identity,transfer]
  | cons r rs ih =>
    simp only [List.cons_append,monodromy,ih,product_assoc]

/-- Exact cycle closure: a full-rank list has a point whenever its
monodromy quadratic has a point in this field. -/
theorem nonsingular_cycle (ms : List (Mat K)) (m : Mat K)
    (h : ∀ r∈ms++[m], det r≠0)
    (hq : (monodromy (ms++[m])).c ≠ 0 → ∃ r : K,
        (monodromy (ms++[m])).c*r^2 + ((monodromy (ms++[m])).d-(monodromy (ms++[m])).a)*r
          -(monodromy (ms++[m])).b=0) :
    ∃ x y : Line K, Rows ms x y ∧ row m y x := by
  have hm : det m≠0 := h m (by simp)
  have hms : ∀ r∈ms, det r≠0 := fun r hr => h r (by simp [hr])
  have hfull := monodromy_nonsingular (ms++[m]) h
  obtain ⟨x,hx⟩ := fixed_of_quadratic_root (monodromy (ms++[m])) hfull hq
  let y := act (monodromy ms) x (monodromy_nonsingular ms hms)
  refine ⟨x,y,rows_monodromy ms hms x,?_⟩
  have heq := monodromy_snoc ms m
  have ht : det (transfer m)≠0 := by rwa [det_transfer]
  have hs : det (monodromy ms)≠0 := monodromy_nonsingular ms hms
  have hx' : proportional (act (product (transfer m) (monodromy ms)) x
      (by rw [det_product]; exact mul_ne_zero ht hs)) x := by
    unfold proportional act at *
    simpa only [heq] using hx
  rw [act_composes (transfer m) (monodromy ms) ht hs] at hx'
  exact (row_transfer m y x hm).mpr hx'


#print axioms det_product
#print axioms apply_nonzero
#print axioms det_transfer
#print axioms row_transfer
#print axioms transfer_solves
#print axioms extend_row
#print axioms singular_row
#print axioms act_composes
#print axioms fixed_quadratic
#print axioms fixed_of_quadratic_root
#print axioms det_transpose
#print axioms row_transpose
#print axioms rows_extend
#print axioms singular_cycle
#print axioms monodromy_nonsingular
#print axioms rows_monodromy
#print axioms collinear_scale
#print axioms row_replace_right
#print axioms product_assoc
#print axioms monodromy_snoc
#print axioms nonsingular_cycle
end ATG.PaperIVLocal1077
