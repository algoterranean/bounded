import Init
namespace RankFollowup.Defect
universe u v
section Defect
variable {R : Type u}
variable (mul sub : R → R → R) (one zero : R)
variable (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
variable (mul_one : ∀ a, mul a one = a)
variable (one_mul : ∀ a, mul one a = a)
variable (mul_sub : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c))
variable (sub_mul : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c))
variable (sub_self : ∀ a, sub a a = zero)
variable (sub_zero : ∀ a, sub a zero = a)
variable (zero_mul : ∀ a, mul zero a = zero)

def defect (A B : R) : R := sub one (mul B A)

include assoc mul_one one_mul mul_sub sub_self in
theorem left_annihilates_defect (A B : R) (h : mul A B = one) :
    mul A (defect mul sub one A B) = zero := by
  unfold defect
  calc
    mul A (sub one (mul B A)) =
      sub (mul A one) (mul A (mul B A)) := mul_sub _ _ _
    _ = sub A (mul (mul A B) A) := by rw [mul_one, ← assoc A B A]
    _ = sub A A := by rw [h, one_mul]
    _ = zero := sub_self _

include assoc mul_one one_mul sub_mul sub_self in
theorem defect_annihilates_right (A B : R) (h : mul A B = one) :
    mul (defect mul sub one A B) B = zero := by
  unfold defect
  calc
    mul (sub one (mul B A)) B =
      sub (mul one B) (mul (mul B A) B) := sub_mul _ _ _
    _ = sub B (mul B (mul A B)) := by rw [one_mul, assoc B A B]
    _ = sub B B := by rw [h, mul_one]
    _ = zero := sub_self _

include assoc mul_one one_mul mul_sub sub_mul sub_self sub_zero zero_mul in
theorem defect_idempotent (A B : R) (h : mul A B = one) :
    mul (defect mul sub one A B) (defect mul sub one A B) =
      defect mul sub one A B := by
  let E := defect mul sub one A B
  have hEB : mul E B = zero :=
    defect_annihilates_right mul sub one zero assoc mul_one one_mul sub_mul sub_self A B h
  change mul E (sub one (mul B A)) = E
  calc
    mul E (sub one (mul B A)) =
      sub (mul E one) (mul E (mul B A)) := mul_sub _ _ _
    _ = sub E (mul (mul E B) A) := by rw [mul_one, ← assoc E B A]
    _ = sub E zero := by rw [hEB, zero_mul]
    _ = E := sub_zero _
end Defect

section Blocks
variable {M : Type u → Type u → Type v}
variable (mul : {I J K : Type u} → M I J → M J K → M I K)
variable (idM : {I : Type u} → M I I)
variable (zeroM : {I J : Type u} → M I J)
variable (assoc : ∀ {I J K L : Type u}
    (A : M I J) (B : M J K) (C : M K L),
    mul (mul A B) C = mul A (mul B C))
variable (zero_mul : ∀ {I J K : Type u} (A : M J K),
    mul (zeroM (I := I) (J := J)) A = zeroM)
variable (mul_zero : ∀ {I J K : Type u} (A : M I J),
    mul A (zeroM (I := J) (J := K)) = zeroM)

def BlockIdentity {I J : Type u} (A B : M I I) (S : M I J) (T : M J I) : Prop :=
  mul A B = idM ∧ mul A S = zeroM ∧ mul T B = zeroM ∧ mul T S = idM

include assoc zero_mul mul_zero in
theorem split_defect_blocks {I J : Type u}
    (A B E : M I I) (S : M I J) (T : M J I)
    (hAB : mul A B = idM) (hAE : mul A E = zeroM)
    (hEB : mul E B = zeroM) (hES : mul E S = S)
    (hTE : mul T E = T) (hTS : mul T S = idM) :
    BlockIdentity (M := M) (I := I) (J := J) mul idM zeroM A B S T := by
  refine ⟨hAB, ?_, ?_, hTS⟩
  · calc
      mul A S = mul A (mul E S) := congrArg (mul A) hES.symm
      _ = mul (mul A E) S := (assoc _ _ _).symm
      _ = zeroM := by rw [hAE, zero_mul]
  · calc
      mul T B = mul (mul T E) B := congrArg (fun X => mul X B) hTE.symm
      _ = mul T (mul E B) := assoc _ _ _
      _ = zeroM := by rw [hEB, mul_zero]
end Blocks

#print axioms left_annihilates_defect
#print axioms defect_annihilates_right
#print axioms defect_idempotent
#print axioms split_defect_blocks
end RankFollowup.Defect
