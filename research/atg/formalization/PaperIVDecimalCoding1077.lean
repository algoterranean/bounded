import PaperIVIndexedChoices1077
namespace ATG.PaperIVCoordinate1077
/-! Positional coding and exact unique 3-CNF clause slack. These are
literal, non-wrapping arithmetic kernels in the PI997 counting reduction,
rather than a claim of a formalized Cook–Levin or #P metatheorem. -/

def encodeDigits (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + base * encodeDigits base ds

theorem encode_cons_mod (base d : ℕ) (ds : List ℕ) (hd : d < base) :
    encodeDigits base (d :: ds) % base = d := by
  simp [encodeDigits, Nat.add_mod, Nat.mod_eq_of_lt hd]

theorem positional_unique {base : ℕ} (hbase : 0 < base) (a b : List ℕ)
    (hlen : a.length = b.length)
    (ha : ∀ d ∈ a, d < base) (hb : ∀ d ∈ b, d < base)
    (heq : encodeDigits base a = encodeDigits base b) :
    a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hx : x < base := ha x (by simp)
      have hy : y < base := hb y (by simp)
      have hxy : x = y := by
        have h := congrArg (· % base) heq
        change encodeDigits base (x :: xs) % base = encodeDigits base (y :: ys) % base at h
        rwa [encode_cons_mod base x xs hx, encode_cons_mod base y ys hy] at h
      subst y
      have hprod : base * encodeDigits base xs = base * encodeDigits base ys := by
        simpa only [encodeDigits, Nat.add_left_cancel_iff] using heq
      have htail := Nat.eq_of_mul_eq_mul_left hbase hprod
      congr 1
      exact ih ys (by simpa using hlen)
        (fun d hd => ha d (by simp [hd])) (fun d hd => hb d (by simp [hd])) htail

theorem positional_add {base : ℕ} (a b : List ℕ) (h : a.length = b.length) :
    encodeDigits base (List.zipWith (·+·) a b) = encodeDigits base a + encodeDigits base b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [encodeDigits]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, encodeDigits, ih ys h, Nat.mul_add]
      omega

def slack (a b : Bool) : ℕ := (if a then 1 else 0) + (if b then 2 else 0)

/-- Each satisfied clause with r true literal occurrences has exactly one
choice of the two indexed 1,2 slack items filling target four. -/
theorem clause_slack_iff (r : ℕ) (hr : r ≤ 3) :
    (∃ a b : Bool, r + slack a b = 4) ↔ 1 ≤ r := by
  constructor
  · rintro ⟨a,b,h⟩
    cases a <;> cases b <;> simp [slack] at h <;> omega
  · intro h
    have hc : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · exact ⟨true,true,rfl⟩
    · exact ⟨false,true,rfl⟩
    · exact ⟨true,false,rfl⟩

theorem slack_unique (r : ℕ) (a b a' b' : Bool)
    (h : r + slack a b = 4) (h' : r + slack a' b' = 4) :
    a = a' ∧ b = b' := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [slack] at * <;> omega

theorem clause_decimal_no_carry (r : ℕ) (hr : r ≤ 3) (a b : Bool) :
    r + slack a b < 10 := by
  cases a <;> cases b <;> simp [slack] <;> omega

#print axioms encode_cons_mod
#print axioms positional_unique
#print axioms positional_add
#print axioms clause_slack_iff
#print axioms slack_unique
#print axioms clause_decimal_no_carry
end ATG.PaperIVCoordinate1077
