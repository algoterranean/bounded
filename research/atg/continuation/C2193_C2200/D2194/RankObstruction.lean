import Std
namespace D2194

-- Actual standard canonical transcript section/retraction (R1436) preserves
-- every cross-tag witness test, not just each diagonal accepting record.
theorem section_cross {Tag Wit Rec : Type} (sec : Tag → Wit → Rec)
    (ret : Tag → Rec → Wit) (a : Tag → Wit) (val : Tag → Wit → Prop)
    (hsec : ∀ t, ret t (sec t (a t)) = a t)
    (hval : ∀ s t, val s (a t) ↔ s=t) (s t : Tag) :
    val s (ret t (sec t (a t))) ↔ s=t := by
  rw [hsec t, hval]

-- The arithmetic core of the quotient-rank obstruction, entirely over
-- integers. Common-denominator scaling transfers rational matrices here.
theorem abs_sum_le_count (xs : List Int) (B : Nat)
    (h : ∀ x ∈ xs, x.natAbs ≤ B) : xs.sum.natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    exact Nat.le_trans (Int.natAbs_add_le a as.sum) (by omega)

theorem error_row_bound {α : Type} (js : List α) (err v : α → Int) (eps M : Nat)
    (he : ∀ j ∈ js, (err j).natAbs ≤ eps)
    (hv : ∀ j ∈ js, (v j).natAbs ≤ M) :
    (js.map (fun j => err j * v j)).sum.natAbs ≤ js.length * eps * M := by
  have hb : ∀ x ∈ js.map (fun j => err j*v j), x.natAbs ≤ eps*M := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (he j hj) (hv j hj)
  simpa only [List.length_map,Nat.mul_assoc] using abs_sum_le_count _ _ hb

-- Positive diagonal scalar beats every off-/on-diagonal error row. In
-- any nonzero kernel vector choose a coordinate of maximal absolute value.
theorem dominated_row_no_kernel {α : Type} (js : List α) (err v : α → Int)
    (i : α) (eps c M : Nat)
    (he : ∀ j ∈ js, (err j).natAbs ≤ eps)
    (hv : ∀ j ∈ js, (v j).natAbs ≤ M)
    (hi : (v i).natAbs=M) (hM : 0<M) (hgap : js.length*eps<c) :
    (c:Int) * v i + (js.map (fun j=>err j*v j)).sum ≠ 0 := by
  intro h
  have hm := error_row_bound js err v eps M he hv
  have hstrict := Nat.mul_lt_mul_of_pos_right hgap hM
  have heq : (c:Int)*v i = -(js.map (fun j=>err j*v j)).sum := by omega
  have ha := congrArg Int.natAbs heq
  rw [Int.natAbs_mul,Int.natAbs_neg,hi] at ha
  simp at ha
  omega

-- In the exact modular case scaled matrix is I+2K. A row at an odd
-- coordinate cannot vanish. A nonzero rational kernel can always be
-- cleared to integer and divided by its common powers of two.
theorem sum_double (xs : List Int) :
    (xs.map (fun x=>2*x)).sum=2*xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem exact_half_row_no_kernel (v : Int) (xs : List Int) (hv : v%2=1) :
    v+(xs.map (fun x=>2*x)).sum≠0 := by
  rw [sum_double]
  omega

-- Compact source receipt supplies a *positive* ordinary FP length bound on
-- rational numerator representation, hence absolute entry height.
-- Here arithmetic comparison is integer magnitude; denominator≥1 only
-- decreases the magnitude of the corresponding rational.
theorem rational_numerator_height (a h den : Nat) (hden : 1≤den)
    (ha : a≤2^h) : a≤(2^h)*den := by
  exact Nat.le_trans ha (by simpa using Nat.mul_le_mul_left (2^h) hden)

-- A protocol leaf factor (one or both sides can compute rational local
-- outputs) contributes only on its own row/column rectangle.
def piece (left right : Bool) (a b : Int) : Int :=
  if left && right then a*b else 0

theorem piece_separates (left right : Bool) (a b : Int) :
    piece left right a b=(if left then a else 0)*(if right then b else 0) := by
  cases left <;> cases right <;> simp [piece]

theorem sum_all_zero {α : Type} (xs : List α) (f : α → Int)
    (hz : ∀ x∈xs, f x=0) : (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,hz a (by simp),ih (fun x hx=>hz x (by simp [hx]))]
    simp

theorem sum_zero_except {α : Type} [DecidableEq α] (xs : List α) (l : α)
    (f : α → Int) (hn : xs.Nodup) (hl : l ∈ xs)
    (hz : ∀ x∈xs, x≠l → f x=0) : (xs.map f).sum=f l := by
  induction xs with
  | nil => simp at hl
  | cons a as ih =>
    have hn' := List.nodup_cons.mp hn
    rw [List.map_cons,List.sum_cons]
    by_cases h:a=l
    · subst a
      have hz' : ∀ x∈as, f x=0 := by
        intro x hx
        exact hz x (by simp [hx]) (by intro he; subst x; exact hn'.1 hx)
      have hs := sum_all_zero as f hz'
      rw [hs]; simp
    · have hl' : l∈as := by simpa [Ne.symm h] using hl
      rw [hz a (by simp) h, ih hn'.2 hl' (fun x hx hne=>hz x (by simp [hx]) hne)]
      simp

-- A certified unique transcript leaf factors its output over row and
-- column data; summing leaf outer products equals the original output.
theorem protocol_leaf_factorization {α : Type} [DecidableEq α]
    (leaves : List α) (l : α) (left right : α→Bool) (a b : α→Int)
    (hn : leaves.Nodup) (hl : l∈leaves)
    (hactive : (left l && right l) = true)
    (hother : ∀ x∈leaves, x≠l → (left x && right x) = false) :
    (leaves.map (fun x => (if left x then a x else 0)*(if right x then b x else 0))).sum=a l*b l := by
  have he : ∀ x, (if left x then a x else 0)*(if right x then b x else 0)=piece (left x) (right x) (a x) (b x) :=
    fun x=> (piece_separates _ _ _ _).symm
  simp only [he]
  rw [sum_zero_except leaves l (fun x=>piece (left x) (right x) (a x) (b x)) hn hl]
  · simp [piece,hactive]
  · intro x hx hne
    simp [piece,hother x hx hne]

#print axioms section_cross
#print axioms abs_sum_le_count
#print axioms error_row_bound
#print axioms dominated_row_no_kernel
#print axioms sum_double
#print axioms exact_half_row_no_kernel
#print axioms rational_numerator_height
#print axioms piece_separates
#print axioms sum_all_zero
#print axioms sum_zero_except
#print axioms protocol_leaf_factorization
end D2194
