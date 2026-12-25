import ProjectiveModPrefix

/-! Actual symmetric rank-one matrix linear section associated with the
homogeneous modular-prefix quadrics. The distinguished chart is forced.
No square-root factorization assumption on the ambient field. -/
namespace ATG.ProjectiveModPrefix
open BigOperators ATGPaperIIITrace
noncomputable section
variable {F : Type*} [Field F] {q r : Nat} {xs : Fin r→Bool}

abbrev Coord (q r : Nat) := Option (Fin (r+1)×Fin q)
def zi (i : Fin (r+1)) (a : Fin q) : Coord q r := some (i,a)

structure RankOnePoint (F : Type*) [Field F] (q r : Nat) (xs : Fin r→Bool) where
  W : Coord q r→Coord q r→F
  nonzero : ∃ a b, W a b≠0
  symm : ∀ a b,W a b=W b a
  minor : ∀ a b c d,W a c*W b d=W a d*W b c
  square : ∀ i a,W (zi i a) (zi i a)=W none (zi i a)
  sum : ∀ i,(∑ a,W none (zi i a))=W none none
  cross : ∀ i a b,a≠b→W (zi i a) (zi i b)=0
  initial : ∀ a,W none (zi ⟨0,by omega⟩ a)=if a.val=0 then W none none else 0
  step : ∀ i a b,b.val≠(a.val+bitNat (xs i))%q→W (zi i.castSucc a) (zi i.succ b)=0

theorem rank_chart (P : RankOnePoint F q r xs) : P.W none none≠0 := by
  intro ht
  have hrow : ∀ a,P.W none a=0 := by
    intro a
    have h := P.minor none a none a
    rw [ht,zero_mul,←P.symm none a] at h
    exact mul_self_eq_zero.mp h.symm
  have hdiag : ∀ a,P.W a a=0 := by
    intro a
    cases a with
    | none => exact ht
    | some a =>
      obtain ⟨i,j⟩ := a
      exact (P.square i j).trans (hrow _)
  obtain ⟨a,b,hab⟩ := P.nonzero
  have h := P.minor a b a b
  rw [hdiag a,hdiag b,zero_mul,←P.symm a b] at h
  exact hab (mul_self_eq_zero.mp h.symm)

theorem rank_chart_product (P : RankOnePoint F q r xs) (a b : Coord q r) :
    P.W none none*P.W a b=P.W none a*P.W none b := by
  have h := P.minor none a none b
  rw [←P.symm none a, mul_comm (P.W none b)] at h
  exact h

/-- Dehomogenization via the actual nonzero chart column, no choice of
square root. -/
def rankToPoint (P : RankOnePoint F q r xs) : Point F q r xs where
  t := P.W none none
  z i a := P.W none (zi i a)
  nonzero := Or.inl (rank_chart P)
  square := by
    intro i a
    rw [←rank_chart_product,P.square]
  sum := fun i=>by rw [P.sum]
  cross := by
    intro i a b h
    rw [←rank_chart_product,P.cross i a b h,mul_zero]
  initial := P.initial
  step := by
    intro i a b h
    rw [←rank_chart_product,P.step i a b h,mul_zero]

def pointCoord (P : Point F q r xs) : Coord q r→F
  | none=>P.t
  | some (i,a)=>P.z i a

/-- Direct second Veronese coordinate lift. -/
def pointToRank (P : Point F q r xs) : RankOnePoint F q r xs where
  W a b := pointCoord P a*pointCoord P b
  nonzero := ⟨none,none,mul_ne_zero (t_ne_zero P) (t_ne_zero P)⟩
  symm := fun a b=>mul_comm _ _
  minor := fun a b c d=>by ac_rfl
  square := P.square
  sum := by
    intro i
    change (∑ a,P.t*P.z i a)=P.t*P.t
    rw [←Finset.mul_sum,P.sum]
  cross := P.cross
  initial := by
    intro a
    change P.t*P.z ⟨0,by omega⟩ a=if a.val=0 then P.t*P.t else 0
    rw [P.initial]; split <;> simp
  step := P.step

theorem rank_point_iff : Nonempty (RankOnePoint F q r xs) ↔ Nonempty (Point F q r xs) :=
  ⟨fun ⟨P⟩=>⟨rankToPoint P⟩,fun ⟨P⟩=>⟨pointToRank P⟩⟩

theorem rank_prefix_iff : Nonempty (RankOnePoint F q r xs) ↔ Nonempty (Prefix q r xs) :=
  rank_point_iff.trans point_exists_iff

theorem rank_factor (P : RankOnePoint F q r xs) (a b : Coord q r) :
    P.W none none * P.W a b = pointCoord (rankToPoint P) a * pointCoord (rankToPoint P) b := by
  have ha : ∀ c : Coord q r,pointCoord (rankToPoint P) c=P.W none c := by
    intro c
    cases c with
    | none => rfl
    | some c => rcases c with ⟨i,j⟩; rfl
  rw [ha,ha]
  exact rank_chart_product P a b

theorem coordinate_dimension : Fintype.card (Coord q r)=(r+1)*q+1 := by
  simp [Coord,Nat.add_comm]

theorem matrix_dimension : Fintype.card (Coord q r×Coord q r)=((r+1)*q+1)^2 := by
  simp [coordinate_dimension,pow_two]

#print axioms rank_chart
#print axioms rank_chart_product
#print axioms rankToPoint
#print axioms pointToRank
#print axioms rank_point_iff
#print axioms rank_prefix_iff
#print axioms rank_factor
#print axioms coordinate_dimension
#print axioms matrix_dimension
end
end ATG.ProjectiveModPrefix
