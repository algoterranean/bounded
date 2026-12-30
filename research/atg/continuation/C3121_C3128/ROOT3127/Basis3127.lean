import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Ring
namespace ATG.Basis3127
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {R A B C K : Type*} [CommRing R] [Fintype A] [Fintype B] [Fintype C] [Fintype K]

def lin {I J:Type*} [Fintype J] (U:I→J→R)(x:J→R)(i:I):R := ∑ j,U i j*x j
def cp (x:K→A→R)(y:K→B→R)(z:K→C→R)(i:A)(j:B)(h:C):R :=
  ∑ l,x l i*y l j*z l h
def M1 (U:A→A→R)(T:A→B→C→R)(i:A)(j:B)(h:C):R := ∑ a,U i a*T a j h
def M2 (V:B→B→R)(T:A→B→C→R)(i:A)(j:B)(h:C):R := ∑ b,V j b*T i b h
def M3 (W:C→C→R)(T:A→B→C→R)(i:A)(j:B)(h:C):R := ∑ c,W h c*T i j c

/-- Acting on a factor coordinate is exactly acting on the original tensor
coordinate, with no assumption of factor uniqueness or Boolean specialization. -/
theorem cp_mode1 (U:A→A→R)(x:K→A→R)(y:K→B→R)(z:K→C→R):
    cp (fun l=>lin U (x l)) y z = M1 U (cp x y z) := by
  funext i j h
  simp only [cp,M1,lin,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem cp_mode2 (V:B→B→R)(x:K→A→R)(y:K→B→R)(z:K→C→R):
    cp x (fun l=>lin V (y l)) z = M2 V (cp x y z) := by
  funext i j h
  simp only [cp,M2,lin,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem cp_mode3 (W:C→C→R)(x:K→A→R)(y:K→B→R)(z:K→C→R):
    cp x y (fun l=>lin W (z l)) = M3 W (cp x y z) := by
  funext i j h
  simp only [cp,M3,lin,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro l hl
  ring

def modes (U:A→A→R)(V:B→B→R)(W:C→C→R)(T:A→B→C→R) :=
  M3 W (M2 V (M1 U T))

theorem cp_modes (U:A→A→R)(V:B→B→R)(W:C→C→R)
    (x:K→A→R)(y:K→B→R)(z:K→C→R):
    cp (fun l=>lin U (x l)) (fun l=>lin V (y l)) (fun l=>lin W (z l)) =
      modes U V W (cp x y z) := by
  rw [cp_mode3,cp_mode2,cp_mode1]
  rfl

theorem modes_sub (U:A→A→R)(V:B→B→R)(W:C→C→R)
    (S T:A→B→C→R):
    modes U V W (fun i j h=>S i j h-T i j h) =
      fun i j h=>modes U V W S i j h-modes U V W T i j h := by
  funext i j h
  simp [modes,M1,M2,M3,mul_sub,Finset.sum_sub_distrib]

/-- Entire cubic coordinate-equation vector, with transformed constant T. -/
theorem coordinate_eq (U:A→A→R)(V:B→B→R)(W:C→C→R)
    (T:A→B→C→R)(x:K→A→R)(y:K→B→R)(z:K→C→R):
    (fun i j h=>modes U V W T i j h-
      cp (fun l=>lin U (x l)) (fun l=>lin V (y l)) (fun l=>lin W (z l)) i j h)
       = modes U V W (fun i j h=>T i j h-cp x y z i j h) := by
  rw [cp_modes,modes_sub]

/-- In characteristic two, errors of Boolean equations transform linearly
    under idempotent coefficients (in the actual F₂ basis these are 0/1). -/
def berr (x:R):R := x*x-x
theorem berr_add (h2:(2:R)=0)(x y:R):berr (x+y)=berr x+berr y := by
  unfold berr
  calc
    (x+y)*(x+y)-(x+y) = (x*x-x)+(y*y-y)+(2:R)*x*y := by ring
    _ = _ := by rw [h2]; ring

theorem berr_coeff (u x:R)(hu:u*u=u):berr (u*x)=u*berr x := by
  unfold berr
  calc
    u*x*(u*x)-u*x = (u*u)*(x*x)-u*x := by ring
    _ = u*(x*x-x) := by rw [hu]; ring

theorem berr_sum {I:Type*}(s:Finset I)(x:I→R)(h2:(2:R)=0):
    berr (∑ i∈s,x i)=∑ i∈s,berr (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [berr]
  | @insert i s hi ih => simp [Finset.sum_insert,hi,berr_add h2,ih]

theorem bool_eq {I J:Type*}[Fintype J]
    (U:I→J→R)(x:J→R)(h2:(2:R)=0)(hu:∀ i j,U i j*U i j=U i j):
    (fun i=>berr (lin U x i))=lin U (fun j=>berr (x j)) := by
  funext i
  unfold lin
  rw [berr_sum _ _ h2]
  apply Finset.sum_congr rfl
  intro j hj
  exact berr_coeff _ _ (hu i j)

-- Fixed physical equation-variable arrays grouped by rank term; actual
-- packet gate substitution is verified separately in native controls.
structure Factors (R A B C K : Type*) where
  x:K→A→R
  y:K→B→R
  z:K→C→R

def tx (U:A→A→R)(V:B→B→R)(W:C→C→R)(s:Factors R A B C K):
    Factors R A B C K :=
  ⟨fun l=>lin U (s.x l),fun l=>lin V (s.y l),fun l=>lin W (s.z l)⟩
def be (s:Factors R A B C K):
    Factors R A B C K :=
  ⟨fun l i=>berr (s.x l i),fun l j=>berr (s.y l j),fun l h=>berr (s.z l h)⟩
def ce (T:A→B→C→R)(s:Factors R A B C K) :=
  fun i j h=>T i j h-cp s.x s.y s.z i j h

theorem tx_bool_eq (U:A→A→R)(V:B→B→R)(W:C→C→R)
    (s:Factors R A B C K)
    (h2:(2:R)=0)(hu:∀ i j,U i j*U i j=U i j)
    (hv:∀ i j,V i j*V i j=V i j)(hw:∀ i j,W i j*W i j=W i j):
    be (tx U V W s)=tx U V W (be s) := by
  cases s with
  | mk x y z =>
    unfold be tx
    have hx : (fun l i=>berr (lin U (x l) i)) = fun l=>lin U (fun j=>berr (x l j)) := by
      funext l; exact bool_eq U (x l) h2 hu
    have hy : (fun l i=>berr (lin V (y l) i)) = fun l=>lin V (fun j=>berr (y l j)) := by
      funext l; exact bool_eq V (y l) h2 hv
    have hz : (fun l i=>berr (lin W (z l) i)) = fun l=>lin W (fun j=>berr (z l j)) := by
      funext l; exact bool_eq W (z l) h2 hw
    rw [hx,hy,hz]

theorem tx_coord_eq (U:A→A→R)(V:B→B→R)(W:C→C→R)
    (T:A→B→C→R)(s:Factors R A B C K):
    ce (modes U V W T) (tx U V W s) = modes U V W (ce T s) := by
  exact coordinate_eq U V W T s.x s.y s.z

abbrev F (R A B C K : Type*) := Factors R A B C K
def IPS (T:A→B→C→R)(P:F R A B C K→
    (A→B→C→R)→F R A B C K→R):Prop :=
  (∀ s,P s (fun _ _ _=>0) ⟨fun _ _=>0,fun _ _=>0,fun _ _=>0⟩=0) ∧
   (∀ s,P s (ce T s) (be s)=1)

/-- Transport both identities, including Boolean placeholders, under actual
mode basis action. For formal identities take R the polynomial ring. -/
theorem ips_transport (U:A→A→R)(V:B→B→R)(W:C→C→R)
    (T:A→B→C→R)(P:F R A B C K→
    (A→B→C→R)→F R A B C K→R)
    (h2:(2:R)=0)(hu:∀ i j,U i j*U i j=U i j)
    (hv:∀ i j,V i j*V i j=V i j)(hw:∀ i j,W i j*W i j=W i j)
    (hP:IPS (modes U V W T) P):
    IPS T (fun s Y Z=>P (tx U V W s) (modes U V W Y) (tx U V W Z)) := by
  constructor
  · intro s
    have hy:modes U V W (fun _ _ _=>0)=fun _ _ _=>0 := by
      funext i j h; simp [modes,M1,M2,M3]
    have hz:tx U V W (⟨fun _ _=>0,fun _ _=>0,fun _ _=>0⟩:F R A B C K)=
        ⟨fun _ _=>0,fun _ _=>0,fun _ _=>0⟩ := by
      unfold tx lin; simp
    change P (tx U V W s) (modes U V W (fun _ _ _=>0)) (tx U V W ⟨fun _ _=>0,fun _ _=>0,fun _ _=>0⟩)=0
    rw [hy,hz]
    exact hP.1 _
  · intro s
    change P (tx U V W s) (modes U V W (ce T s)) (tx U V W (be s))=1
    rw [←tx_coord_eq U V W T s,←tx_bool_eq U V W s h2 hu hv hw]
    exact hP.2 _

-- Inverse verified by the actual finite binary Gaussian elimination is a
-- linear left/right inverse of every factor assignment (also over an extension).
theorem lin_inverse {I:Type*}[Fintype I][DecidableEq I]
    (V U:I→I→R)(x:I→R)
    (h:∀ i j,(∑ a,V i a*U a j) = if i=j then 1 else 0):
    lin V (lin U x)=x := by
  funext i
  simp only [lin,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ a, V i a * (U a j * x j) =
        ∑ j,(∑ a,V i a*U a j)*x j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = x i := by
      simp only [h]
      simp [ite_mul,Finset.sum_ite_eq]

theorem M1_inverse [DecidableEq A](U' U:A→A→R)(T:A→B→C→R)
    (h:∀ i j,(∑ a,U' i a*U a j) = if i=j then 1 else 0):
    M1 U' (M1 U T)=T := by
  funext i j k
  exact congrFun (lin_inverse U' U (fun a=>T a j k) h) i

theorem M2_inverse [DecidableEq B](V' V:B→B→R)(T:A→B→C→R)
    (h:∀ i j,(∑ a,V' i a*V a j) = if i=j then 1 else 0):
    M2 V' (M2 V T)=T := by
  funext i j k
  exact congrFun (lin_inverse V' V (fun b=>T i b k) h) j

theorem M3_inverse [DecidableEq C](W' W:C→C→R)(T:A→B→C→R)
    (h:∀ i j,(∑ a,W' i a*W a j) = if i=j then 1 else 0):
    M3 W' (M3 W T)=T := by
  funext i j k
  exact congrFun (lin_inverse W' W (fun c=>T i j c) h) k

/-- The inverse must act in reverse composition order. No tensor is
    identified through a mere standard SAT-equivalence assertion. -/
theorem modes_inverse [DecidableEq A][DecidableEq B][DecidableEq C]
    (U' U:A→A→R)(V' V:B→B→R)(W' W:C→C→R)(T:A→B→C→R)
    (hu:∀ i j,(∑ a,U' i a*U a j) = if i=j then 1 else 0)
    (hv:∀ i j,(∑ a,V' i a*V a j) = if i=j then 1 else 0)
    (hw:∀ i j,(∑ a,W' i a*W a j) = if i=j then 1 else 0):
    M1 U' (M2 V' (M3 W' (modes U V W T)))=T := by
  unfold modes
  rw [M3_inverse W' W _ hw,M2_inverse V' V _ hv,M1_inverse U' U _ hu]

theorem modes_injective [DecidableEq A][DecidableEq B][DecidableEq C]
    (U' U:A→A→R)(V' V:B→B→R)(W' W:C→C→R)
    (hu:∀ i j,(∑ a,U' i a*U a j) = if i=j then 1 else 0)
    (hv:∀ i j,(∑ a,V' i a*V a j) = if i=j then 1 else 0)
    (hw:∀ i j,(∑ a,W' i a*W a j) = if i=j then 1 else 0):
    Function.Injective (modes U V W) := by
  intro S T h
  have g:=congrArg (fun t=>M1 U' (M2 V' (M3 W' t))) h
  simpa only [modes_inverse U' U V' V W' W _ hu hv hw] using g

theorem tx_inverse [DecidableEq A][DecidableEq B][DecidableEq C]
    (U' U:A→A→R)(V' V:B→B→R)(W' W:C→C→R)(s:F R A B C K)
    (hu:∀ i j,(∑ a,U' i a*U a j) = if i=j then 1 else 0)
    (hv:∀ i j,(∑ a,V' i a*V a j) = if i=j then 1 else 0)
    (hw:∀ i j,(∑ a,W' i a*W a j) = if i=j then 1 else 0):
    tx U' V' W' (tx U V W s)=s := by
  cases s with
  | mk x y z =>
    simp only [tx]
    have hx:(fun l=>lin U' (lin U (x l)))=x := by
      funext l; exact lin_inverse U' U (x l) hu
    have hy:(fun l=>lin V' (lin V (y l)))=y := by
      funext l; exact lin_inverse V' V (y l) hv
    have hz:(fun l=>lin W' (lin W (z l)))=z := by
      funext l; exact lin_inverse W' W (z l) hw
    rw [hx,hy,hz]

theorem rank_witness_equiv [DecidableEq A][DecidableEq B][DecidableEq C]
    (U' U:A→A→R)(V' V:B→B→R)(W' W:C→C→R)(T:A→B→C→R)
    (hu:∀ i j,(∑ a,U' i a*U a j) = if i=j then 1 else 0)
    (hv:∀ i j,(∑ a,V' i a*V a j) = if i=j then 1 else 0)
    (hw:∀ i j,(∑ a,W' i a*W a j) = if i=j then 1 else 0)
    (hu2:∀ i j,(∑ a,U i a*U' a j) = if i=j then 1 else 0)
    (hv2:∀ i j,(∑ a,V i a*V' a j) = if i=j then 1 else 0)
    (hw2:∀ i j,(∑ a,W i a*W' a j) = if i=j then 1 else 0):
    (∃ s:F R A B C K,cp s.x s.y s.z=T) ↔
    (∃ s:F R A B C K,cp s.x s.y s.z=modes U V W T) := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨tx U V W s,?_⟩
    change cp (fun l=>lin U (s.x l)) (fun l=>lin V (s.y l)) (fun l=>lin W (s.z l))=_
    rw [cp_modes,hs]
  · rintro ⟨s,hs⟩
    let t:=tx U' V' W' s
    refine ⟨t,?_⟩
    apply modes_injective U' U V' V W' W hu hv hw
    have ht:tx U V W t=s:=tx_inverse U U' V V' W W' s hu2 hv2 hw2
    calc
      modes U V W (cp t.x t.y t.z) =
          cp (tx U V W t).x (tx U V W t).y (tx U V W t).z := (cp_modes U V W t.x t.y t.z).symm
      _ = modes U V W T := by rw [ht,hs]

-- Independent tensor legs commute, so the actual forward and reverse
-- compiler may use the same fixed separable coordinate order.
theorem M2_M1 (U:A→A→R)(V:B→B→R)(T:A→B→C→R):
    M2 V (M1 U T)=M1 U (M2 V T) := by
  funext i j h
  simp only [M1,M2,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem M3_M1 (U:A→A→R)(W:C→C→R)(T:A→B→C→R):
    M3 W (M1 U T)=M1 U (M3 W T) := by
  funext i j h
  simp only [M1,M3,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem M3_M2 (V:B→B→R)(W:C→C→R)(T:A→B→C→R):
    M3 W (M2 V T)=M2 V (M3 W T) := by
  funext i j h
  simp only [M2,M3,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  ring

theorem modes_inverse_same_order [DecidableEq A][DecidableEq B][DecidableEq C]
    (U' U:A→A→R)(V' V:B→B→R)(W' W:C→C→R)(T:A→B→C→R)
    (hu:∀ i j,(∑ a,U' i a*U a j) = if i=j then 1 else 0)
    (hv:∀ i j,(∑ a,V' i a*V a j) = if i=j then 1 else 0)
    (hw:∀ i j,(∑ a,W' i a*W a j) = if i=j then 1 else 0):
    modes U' V' W' (modes U V W T)=T := by
  unfold modes
  rw [M3_M2 V' W',M3_M1 U' W', M2_M1 U' V']
  exact modes_inverse U' U V' V W' W T hu hv hw

#print axioms cp_mode1
#print axioms cp_mode2
#print axioms cp_mode3
#print axioms cp_modes
#print axioms coordinate_eq
#print axioms berr_add
#print axioms berr_coeff
#print axioms bool_eq
#print axioms tx_bool_eq
#print axioms tx_coord_eq
#print axioms ips_transport
#print axioms lin_inverse
#print axioms modes_inverse
#print axioms modes_injective
#print axioms tx_inverse
#print axioms rank_witness_equiv
#print axioms M2_M1
#print axioms M3_M1
#print axioms M3_M2
#print axioms modes_inverse_same_order
end ATG.Basis3127
