import Std
namespace G3300

theorem maximum_absent {B : Type} (present : B → Prop) (basisSize : Nat → Prop)
    (k : Nat) (maximum : ¬ basisSize (k+1)) (b : B)
    (outside : present b → basisSize (k+1)) : ¬ present b :=
  fun h => maximum (outside h)

theorem slack_exact (r ν ell h : Nat)
    (rank : ν ≤ r) (low : ell ≤ r-ν)
    (least : h ≤ r-ν-ell) (cert : r-ell-h ≤ ν) :
    ν = r-ell-h := by omega

-- Boolean row combination: literal equal row values imply any XOR combination.
def xorSum : List Bool → Bool
  | [] => false
  | a::as => a ^^ xorSum as

theorem xorSum_map {A : Type} (L : List A) (v w : A→Bool)
    (same : ∀ a∈L, v a=w a) :
    xorSum (L.map v)=xorSum (L.map w) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,xorSum]
    rw [same a (by simp),ih (fun b hb=>same b (List.mem_cons_of_mem _ hb))]

theorem xorSum_append (X Y : List Bool) :
    xorSum (X++Y)=(xorSum X ^^ xorSum Y) := by
  induction X with
  | nil => simp [xorSum]
  | cons x xs ih =>
    simp only [List.cons_append,xorSum,ih]
    cases x <;> cases xorSum xs <;> cases xorSum Y <;> decide

theorem span_blocked {A W : Type} (solve : A→Prop) (valid : W→Prop)
    (lift : ∀ a, solve a → ∃ w, valid w)
    (negative : ∀ w, ¬valid w) : ∀ a, ¬solve a := by
  intro a ha
  obtain ⟨w,hw⟩ := lift a ha
  exact negative w hw

#print axioms maximum_absent
#print axioms slack_exact
#print axioms xorSum_map
#print axioms xorSum_append
#print axioms span_blocked
end G3300
