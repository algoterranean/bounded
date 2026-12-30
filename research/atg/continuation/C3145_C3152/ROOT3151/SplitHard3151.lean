import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.ZMod.Basic
open scoped BigOperators
open Module
namespace ATG.SplitHard3151
noncomputable section
variable {K : Type*} [Field K]
variable {D I J H L : Type*} [Fintype D] [Fintype L]
variable [DecidableEq D] [DecidableEq L]

def padDia (S : I → J → H → K) : Sum D I → Sum D J → Sum D H → K
  | .inl i, .inl j, .inl h => if i=j ∧ j=h then 1 else 0
  | .inr i, .inr j, .inr h => S i j h
  | _,_,_ => 0

/-- The diagonal coordinates of the third factors span the entire diagonal mode. -/
theorem diagonal_span (S : I → J → H → K)
    (a : L → Sum D I → K)(b : L → Sum D J → K)(c : L → Sum D H → K)
    (h : ∀ i j k, (∑ l,a l i*b l j*c l k)=padDia S i j k) :
    Submodule.span K (Set.range (fun l (d:D) => c l (.inl d))) = ⊤ := by
  apply top_unique
  intro v _
  have hb : ∀ d:D, (Pi.single d (1:K) : D → K) ∈
      Submodule.span K (Set.range (fun l (e:D) => c l (.inl e))) := by
    intro d
    have hsum : (∑ l, (a l (.inl d)*b l (.inl d)) • (fun e:D => c l (.inl e))) =
        Pi.single d (1:K) := by
      ext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h]
      simp [padDia, Pi.single_apply, eq_comm]
    rw [← hsum]
    exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,rfl⟩))
  have hv : (∑ d:D, v d • (Pi.single d (1:K) : D → K)) = v := by
    ext e
    simp [Pi.single_apply]
  rw [← hv]
  exact Submodule.sum_mem _ (fun d _ => Submodule.smul_mem _ _ (hb d))

/-- A spanning third-mode family admits an indexed basis, allowing the
    corresponding full factors to be killed while fixing the remaining mode. -/
theorem kill_pivots (c : L → Sum D H → K)
    (hs : Submodule.span K (Set.range (fun l (d:D) => c l (.inl d))) = ⊤) :
    ∃ P : Finset L, P.card = Fintype.card D ∧
      ∃ f : (D → K) →ₗ[K] (H → K),
        ∀ l∈P, f (fun d => c l (.inl d)) = fun h => c l (.inr h) := by
  classical
  let v : L → D → K := fun l d => c l (.inl d)
  obtain ⟨κ, e, he, hspan, hi⟩ := exists_linearIndependent' K v
  letI : Fintype κ := Fintype.ofInjective e he
  let B : Basis κ K (D → K) := Basis.mk hi (by simpa [v,hs] using hspan.ge)
  let P := Finset.univ.map ⟨e,he⟩
  have hc : P.card = Fintype.card D := by
    simp only [P,Finset.card_map,Finset.card_univ]
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  refine ⟨P,hc,B.constr K (fun i h => c (e i) (.inr h)),?_⟩
  intro l hl
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hl
  simpa [B,v] using Basis.constr_basis B K (fun i h => c (e i) (.inr h)) i

/-- Projecting the old first/second modes and correcting the third mode
    by a linear map leaves the old tensor unchanged. -/
theorem project_old (S : I → J → H → K)
    (a : L → Sum D I → K)(b : L → Sum D J → K)(c : L → Sum D H → K)
    (h : ∀ i j k, (∑ l,a l i*b l j*c l k)=padDia S i j k)
    (f : (D → K) →ₗ[K] (H → K))(i:I)(j:J) :
    (∑ l,(a l (.inr i)*b l (.inr j)) •
      ((fun k => c l (.inr k)) - f (fun d => c l (.inl d)))) = S i j := by
  have hzero : (∑ l,(a l (.inr i)*b l (.inr j)) •
      (fun d :D => c l (.inl d))) = 0 := by
    ext d
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact h (.inr i) (.inr j) (.inl d)
  have hold : (∑ l,(a l (.inr i)*b l (.inr j)) •
      (fun k:H => c l (.inr k))) = S i j := by
    ext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact h (.inr i) (.inr j) (.inr k)
  simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, hzero, hold,
    map_zero, sub_zero]

/-- Exact diagonal direct-sum lower bound: a k-term representation of
    D_d ⊕ S leaves at most k-d terms for S. -/
theorem diagonal_additive_lower (S : I → J → H → K)
    (a : L → Sum D I → K)(b : L → Sum D J → K)(c : L → Sum D H → K)
    (h : ∀ i j k, (∑ l,a l i*b l j*c l k)=padDia S i j k) :
    ∃ Q : Finset L, Q.card + Fintype.card D = Fintype.card L ∧
      ∃ c' : L → H → K, ∀ i j k,
        (∑ l∈Q, a l (.inr i)*b l (.inr j)*c' l k)=S i j k := by
  obtain ⟨P,hcard,f,hkill⟩ := kill_pivots c (diagonal_span S a b c h)
  let c' : L → H → K := fun l => (fun k => c l (.inr k)) - f (fun d => c l (.inl d))
  refine ⟨Finset.univ \ P, ?_,c',?_⟩
  · rw [← hcard,Finset.card_sdiff, Finset.inter_univ,Finset.card_univ]
    exact Nat.sub_add_cancel (Finset.card_le_univ P)
  intro i j k
  have hz : ∀ l∈P, a l (.inr i)*b l (.inr j)*c' l k=0 := by
    intro l hl
    simp [c',hkill l hl]
  have hs := congrFun (project_old S a b c h f i j) k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hs
  change (∑ l, a l (.inr i)*b l (.inr j)*c' l k)=_ at hs
  rw [← Finset.sum_sdiff (Finset.subset_univ P)] at hs
  simpa [Finset.sum_eq_zero hz] using hs

/-- Factor coordinates for disjoint rank slots; every mixed-mode entry vanishes,
    and the original diagonal coordinates are unchanged by constant specialization. -/
def disjointFactor {R D I L M : Type*} [Zero R] (a:L→D→R)(b:M→I→R) :
    Sum L M → Sum D I → R
  | .inl l,.inl d => a l d
  | .inr m,.inr i => b m i
  | _,_ => 0

theorem disjoint_residual {R D I J H L M : Type*} [CommRing R]
    [Fintype L][Fintype M]
    (a:L→D→R)(b:L→D→R)(c:L→D→R)
    (x:M→I→R)(y:M→J→R)(z:M→H→R)
    (i:Sum D I)(j:Sum D J)(k:Sum D H) :
    (∑ l : Sum L M, disjointFactor a x l i * disjointFactor b y l j *
      disjointFactor c z l k) =
    (match i,j,k with
      | .inl i,.inl j,.inl k => ∑ l:L,a l i*b l j*c l k
      | .inr i,.inr j,.inr k => ∑ l:M,x l i*y l j*z l k
      | _,_,_ => 0) := by
  rw [Fintype.sum_sum_type]
  cases i <;> cases j <;> cases k <;> simp [disjointFactor]

/-- A false full IPS can pass every nonbinary extension decomposition
    whenever one Boolean-placeholder value is 1. -/
def falseIPS {R N : Type*} [CommRing R] [Fintype N] (z:N→R) : R :=
    1 - ∏ j, (1-z j)

theorem falseIPS_zero {R N : Type*} [CommRing R] [Fintype N] :
    falseIPS (fun _ : N => (0:R)) = 0 := by simp [falseIPS]

theorem falseIPS_at_error_one {R N : Type*} [CommRing R] [Fintype N]
    (z:N→R)(i:N)(h:z i=1) : falseIPS z=1 := by
  classical
  have hp : (∏ j, (1-z j))=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h,sub_self])
  simp [falseIPS,hp]

#print axioms disjoint_residual
#print axioms falseIPS_zero
#print axioms falseIPS_at_error_one
#print axioms diagonal_span
#print axioms kill_pivots
#print axioms project_old
#print axioms diagonal_additive_lower
end
end ATG.SplitHard3151
