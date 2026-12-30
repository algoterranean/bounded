import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Eval
namespace ATG.C3131
open scoped BigOperators
variable {R S:Type*} [CommSemiring R] [CommSemiring S] {m:ℕ}
abbrev I (m:ℕ):=Fin (m+1)
def repr (φ:R→+*S) (e:I m→S) (v:I m→R) : S :=
  ∑ i, φ (v i)*e i
def addCoord (a b:I m→R) : I m→R := fun i=>a i+b i
def mulCoord (μ:I m→I m→I m→R) (a b:I m→R) : I m→R :=
  fun h=>∑ i,∑ j, μ i j h*a i*b j
def embed (x:R) : I m→R := fun i=>if i=0 then x else 0

theorem repr_add (φ:R→+*S) (e:I m→S) (a b:I m→R) :
    repr φ e (addCoord a b)=repr φ e a+repr φ e b := by
  simp [repr,addCoord,map_add,add_mul,Finset.sum_add_distrib]

theorem repr_embed (φ:R→+*S) (e:I m→S) (h0:e 0=1) (x:R) :
    repr φ e (embed x)=φ x := by
  simp [repr,embed,apply_ite,ite_mul,h0]

-- Multiplication table coordinates, valid over an arbitrary coefficient ring.
-- For the actual task R=F2[X,Y,Z], S=GF(2^m)[X,Y,Z]; table entries
-- are binary constants, hence the emitted gates only use 0,1,+,*.
theorem repr_mul (φ:R→+*S) (e:I m→S) (μ:I m→I m→I m→R)
    (hm:∀ i j,e i*e j=∑ h,φ (μ i j h)*e h) (a b:I m→R) :
    repr φ e (mulCoord μ a b)=repr φ e a*repr φ e b := by
  calc
    repr φ e (mulCoord μ a b) =
      ∑ h, ∑ i, ∑ j, φ (μ i j h)*φ (a i)*φ (b j)*e h := by
        simp [repr,mulCoord,map_sum,map_mul,Finset.sum_mul]
    _ = ∑ i,∑ j,∑ h,φ (μ i j h)*φ (a i)*φ (b j)*e h := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ i,∑ j,(φ (a i)*φ (b j))*(∑ h,φ (μ i j h)*e h) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h _
        ring
    _ = repr φ e a*repr φ e b := by
        simp only [repr,←hm]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        ring

inductive Expr (R:Type*) (m:ℕ) where
  | const : (I m→R)→Expr R m
  | input : Nat→Expr R m
  | add : Expr R m→Expr R m→Expr R m
  | mul : Expr R m→Expr R m→Expr R m

def evalCoords (μ:I m→I m→I m→R) (x:Nat→R) : Expr R m→I m→R
  | .const c=>c
  | .input i=>embed (x i)
  | .add a b=>addCoord (evalCoords μ x a) (evalCoords μ x b)
  | .mul a b=>mulCoord μ (evalCoords μ x a) (evalCoords μ x b)
def evalExt (φ:R→+*S) (e:I m→S) (x:Nat→R) : Expr R m→S
  | .const c=>repr φ e c
  | .input i=>φ (x i)
  | .add a b=>evalExt φ e x a+evalExt φ e x b
  | .mul a b=>evalExt φ e x a*evalExt φ e x b

theorem eval_descent (φ:R→+*S) (e:I m→S) (μ:I m→I m→I m→R)
    (h0:e 0=1) (hm:∀ i j,e i*e j=∑ h,φ (μ i j h)*e h)
    (x:Nat→R) (c:Expr R m) :
    repr φ e (evalCoords μ x c)=evalExt φ e x c := by
  induction c with
  | const c=>rfl
  | input i=>exact repr_embed φ e h0 (x i)
  | add a b ha hb=>simp [evalCoords,evalExt,repr_add,ha,hb]
  | mul a b ha hb=>simp [evalCoords,evalExt,repr_mul φ e μ hm,ha,hb]

-- Any faithful coordinate expansion sends the extension identity 0 or 1
-- to the corresponding binary polynomial in coefficient coordinate 0.
theorem identity_descent (φ:R→+*S) (e:I m→S) (μ:I m→I m→I m→R)
    (h0:e 0=1) (hm:∀ i j,e i*e j=∑ h,φ (μ i j h)*e h)
    (hinj:Function.Injective (repr φ e))
    (x:Nat→R) (c:Expr R m) (b:R) (h:evalExt φ e x c=φ b) :
    evalCoords μ x c 0=b := by
  have he:repr φ e (evalCoords μ x c)=repr φ e (embed b) := by
    rw [eval_descent φ e μ h0 hm,repr_embed φ e h0,h]
  rw [hinj he]
  simp [embed]

-- Faithfulness lifts coefficientwise to the actual formal polynomial
-- ring; no evaluating at Boolean or finite-field points.
theorem polynomial_repr_injective {σ:Type*}
    (φ:R→+*S) (e:I m→S) (hinj:Function.Injective (repr φ e)) :
    Function.Injective (repr (MvPolynomial.map (σ:=σ) φ) (fun i=>MvPolynomial.C (e i))) := by
  intro v w h
  funext i
  apply MvPolynomial.ext
  intro d
  have hc (a:I m→MvPolynomial σ R) :
      MvPolynomial.coeff d (repr (MvPolynomial.map φ) (fun i=>MvPolynomial.C (e i)) a) =
      repr φ e (fun j=>MvPolynomial.coeff d (a j)) := by
    unfold repr
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,mul_comm]
  have hd:=congrArg (MvPolynomial.coeff d) h
  rw [hc v,hc w] at hd
  exact congrFun (hinj hd) i

theorem polynomial_table {σ:Type*}
    (φ:R→+*S) (e:I m→S) (μ:I m→I m→I m→R)
    (hm:∀i j,e i*e j=∑ h,φ (μ i j h)*e h) (i j:I m) :
    MvPolynomial.C (σ:=σ) (e i)*MvPolynomial.C (e j) =
      ∑ h,MvPolynomial.map φ (MvPolynomial.C (μ i j h))*MvPolynomial.C (e h) := by
  simp only [MvPolynomial.map_C,←map_mul,←map_sum,hm]

theorem formal_identity_descent {σ:Type*}
    (φ:R→+*S) (e:I m→S) (μ:I m→I m→I m→R)
    (h0:e 0=1) (hm:∀ i j,e i*e j=∑ h,φ (μ i j h)*e h)
    (hinj:Function.Injective (repr φ e))
    (x:Nat→MvPolynomial σ R) (c:Expr (MvPolynomial σ R) m) (b:MvPolynomial σ R)
    (h:evalExt (MvPolynomial.map φ) (fun i=>MvPolynomial.C (e i)) x c=MvPolynomial.map φ b) :
    evalCoords (fun i j l=>MvPolynomial.C (μ i j l)) x c 0=b := by
  exact identity_descent (MvPolynomial.map φ) (fun i=>MvPolynomial.C (e i))
    (fun i j l=>MvPolynomial.C (μ i j l)) (by simp [h0])
    (polynomial_table φ e μ hm) (polynomial_repr_injective φ e hinj) x c b h

#print axioms repr_add
#print axioms repr_embed
#print axioms repr_mul
#print axioms eval_descent
#print axioms identity_descent
#print axioms polynomial_repr_injective
#print axioms polynomial_table
#print axioms formal_identity_descent
end ATG.C3131
