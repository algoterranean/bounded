import PNP.Meta.PADefinability

/-!
# Camp 4, Pitch 2: the β-existence lemma

The β-function formula (`dbeta`) can *express* sequence access; this
file proves it can *reach* every sequence — the classical
Chinese-Remainder argument, built from bare-core `Nat.gcd`:

- `bezout_nat` — **Bézout in `Nat`**, disjunctive form: for all
  `m n` there are `u v` with `m·u = n·v + gcd` or `n·v = m·u + gcd`
  (Euclidean descent on `gcd_rec`; no `Int`, no Mathlib).
- `euclid_coprime` — Euclid's lemma from Bézout: `gcd g b = 1` and
  `g ∣ b·x` give `g ∣ x`.
- `coprime_mul` — coprimality is multiplicative.
- `crt2` — the two-modulus CRT, fully constructive: the solution is
  `r + m·(u·d)` for an explicit shift `d`.
- `modAt_coprime` — the β-moduli `(i+1)·b + 1` are pairwise coprime
  once `b` absorbs the index differences; `factN` (with
  `dvd_factN`) supplies such a `b`.
- `crt_seq` — the `n`-fold CRT, by offset-parametrized induction on
  the sequence with `prodMods` products.
- ⭐⭐ `beta_exists`: **every finite sequence of naturals is
  `β`-coded** — `∀ xs, ∃ a b, ∀ i < |xs|, β(a,b,i) = xsᵢ`.
- `dbeta_captures`: the same fact through the *formula* `dbeta` —
  the definable β reaches every sequence.

With this, an existential over `(a, b)` in a `DFormula` ranges over
codes of arbitrary finite sequences: the door to internalizing
course-of-values recursion — the `substDC` and `IsProofC` graphs —
is open.
-/

namespace PNP.Meta.PA

-- ============================================================================
-- Section 1: factorials
-- ============================================================================

def factN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factN n

theorem factN_pos : ∀ n, 0 < factN n
  | 0 => by show 0 < 1; omega
  | n + 1 => Nat.mul_pos (by omega) (factN_pos n)

theorem self_le_factN : ∀ n, n ≤ factN n
  | 0 => by show 0 ≤ 1; omega
  | n + 1 => Nat.le_mul_of_pos_right _ (factN_pos n)

theorem dvd_factN : ∀ (n d : Nat), 0 < d → d ≤ n → d ∣ factN n
  | 0, d, hd, hdn => absurd hdn (by omega)
  | n + 1, d, hd, hdn => by
      rcases Nat.lt_or_ge d (n + 1) with h | h
      · exact Nat.dvd_trans (dvd_factN n d hd (by omega))
          (Nat.dvd_mul_left _ _)
      · have hde : d = n + 1 := by omega
        subst hde
        exact Nat.dvd_mul_right _ _

-- ============================================================================
-- Section 2: Bézout in Nat, and Euclid's lemma
-- ============================================================================

/-- **Bézout, disjunctive Nat form** — by Euclidean descent. -/
theorem bezout_nat : ∀ m n : Nat, ∃ u v : Nat,
    m * u = n * v + Nat.gcd m n ∨ n * v = m * u + Nat.gcd m n
  | 0, n => ⟨0, 1, by
      right
      rw [Nat.gcd_zero_left]
      omega⟩
  | m + 1, n => by
      have hlt : n % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
      obtain ⟨u', v', hc⟩ := bezout_nat (n % (m + 1)) (m + 1)
      have hg : Nat.gcd (m + 1) n = Nat.gcd (n % (m + 1)) (m + 1) :=
        Nat.gcd_rec (m + 1) n
      have hdm : (m + 1) * (n / (m + 1)) + n % (m + 1) = n :=
        Nat.div_add_mod n (m + 1)
      rcases hc with hc | hc
      · refine ⟨n / (m + 1) * u' + v', u', Or.inr ?_⟩
        rw [hg]
        calc n * u' = ((m + 1) * (n / (m + 1)) + n % (m + 1)) * u' := by
              rw [hdm]
          _ = (m + 1) * (n / (m + 1)) * u' + (n % (m + 1)) * u' := by
              rw [Nat.add_mul ((m + 1) * (n / (m + 1))) (n % (m + 1)) u']
          _ = (m + 1) * (n / (m + 1)) * u' +
              ((m + 1) * v' + Nat.gcd (n % (m + 1)) (m + 1)) := by rw [hc]
          _ = (m + 1) * (n / (m + 1) * u' + v') +
              Nat.gcd (n % (m + 1)) (m + 1) := by
              rw [Nat.mul_add, ← Nat.mul_assoc]
              omega
      · refine ⟨v' + n / (m + 1) * u', u', Or.inl ?_⟩
        rw [hg]
        calc (m + 1) * (v' + n / (m + 1) * u')
            = (m + 1) * v' + (m + 1) * (n / (m + 1)) * u' := by
              rw [Nat.mul_add, ← Nat.mul_assoc]
          _ = ((n % (m + 1)) * u' + Nat.gcd (n % (m + 1)) (m + 1)) +
              (m + 1) * (n / (m + 1)) * u' := by rw [hc]
          _ = ((m + 1) * (n / (m + 1)) + n % (m + 1)) * u' +
              Nat.gcd (n % (m + 1)) (m + 1) := by
              rw [Nat.add_mul ((m + 1) * (n / (m + 1))) (n % (m + 1)) u']
              omega
          _ = n * u' + Nat.gcd (n % (m + 1)) (m + 1) := by rw [hdm]
  termination_by m _ => m
  decreasing_by exact hlt

/-- **Euclid's lemma** from Bézout: a number coprime to `b` dividing
    `b·x` divides `x`. -/
theorem euclid_coprime {g b x : Nat} (hco : Nat.gcd g b = 1)
    (h : g ∣ b * x) : g ∣ x := by
  obtain ⟨u, v, hc⟩ := bezout_nat g b
  obtain ⟨w, hw⟩ := h
  rw [hco] at hc
  rcases hc with hc | hc
  · -- g·u = b·v + 1: x·g·u = x·b·v + x = v·(b·x) + x = v·g·w + x
    have key : x * (g * u) = v * (g * w) + x := by
      calc x * (g * u) = x * (b * v + 1) := by rw [hc]
        _ = x * (b * v) + x := by rw [Nat.mul_add]; omega
        _ = b * x * v + x := by
            rw [Nat.mul_comm b x, Nat.mul_assoc]
        _ = g * w * v + x := by rw [hw]
        _ = v * (g * w) + x := by rw [Nat.mul_comm (g * w) v]
    have e1 : x * (g * u) = g * (x * u) := by
      rw [← Nat.mul_assoc, Nat.mul_comm x g, Nat.mul_assoc]
    have e2 : v * (g * w) = g * (v * w) := by
      rw [← Nat.mul_assoc, Nat.mul_comm v g, Nat.mul_assoc]
    rw [e1, e2] at key
    have hx : x = g * (x * u) - g * (v * w) := by omega
    rw [hx]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  · -- b·v = g·u + 1: x·b·v = x·g·u + x, and x·b·v = v·g·w
    have key : g * (v * w) = g * (x * u) + x := by
      calc g * (v * w) = g * w * v := by
            rw [← Nat.mul_assoc, Nat.mul_comm (g * w) v,
              ← Nat.mul_assoc, Nat.mul_comm v g, Nat.mul_assoc]
        _ = b * x * v := by rw [hw]
        _ = x * (b * v) := by rw [Nat.mul_comm b x, Nat.mul_assoc]
        _ = x * (g * u + 1) := by rw [hc]
        _ = x * (g * u) + x := by rw [Nat.mul_add]; omega
        _ = g * (x * u) + x := by
            rw [← Nat.mul_assoc, Nat.mul_comm x g, Nat.mul_assoc]
    have hx : x = g * (v * w) - g * (x * u) := by omega
    rw [hx]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

/-- Coprimality is multiplicative on the left. -/
theorem coprime_mul {x y z : Nat}
    (hx : Nat.gcd x z = 1) (hy : Nat.gcd y z = 1) :
    Nat.gcd (x * y) z = 1 := by
  have hga : Nat.gcd (Nat.gcd (x * y) z) x = 1 := by
    apply Nat.dvd_one.mp
    rw [← hx]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right (x * y) z))
  have hgb : Nat.gcd (x * y) z ∣ y :=
    euclid_coprime hga (Nat.gcd_dvd_left (x * y) z)
  apply Nat.dvd_one.mp
  rw [← hy]
  exact Nat.dvd_gcd hgb (Nat.gcd_dvd_right (x * y) z)

-- ============================================================================
-- Section 3: the two-modulus CRT, constructive
-- ============================================================================

theorem crt2_aux {m n u v : Nat} (hn : 0 < n)
    (hbez : m * u = n * v + 1) (r s : Nat) :
    ∃ a : Nat, a % m = r % m ∧ a % n = s % n := by
  refine ⟨r + m * (u * (s + n * (r + 1) - r)), ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
  · have hr : r ≤ n * (r + 1) := by
      have h1 : r + 1 ≤ n * (r + 1) := Nat.le_mul_of_pos_left (r + 1) hn
      omega
    have hd : r + (s + n * (r + 1) - r) = s + n * (r + 1) := by omega
    have hexp : m * (u * (s + n * (r + 1) - r)) =
        n * (v * (s + n * (r + 1) - r)) + (s + n * (r + 1) - r) := by
      rw [← Nat.mul_assoc, hbez, Nat.add_mul, Nat.mul_assoc]
      omega
    rw [hexp]
    have e1 : r + (n * (v * (s + n * (r + 1) - r)) + (s + n * (r + 1) - r)) =
        (r + (s + n * (r + 1) - r)) + n * (v * (s + n * (r + 1) - r)) := by
      omega
    rw [e1, Nat.add_mul_mod_self_left, hd, Nat.add_mul_mod_self_left]

/-- **The two-modulus Chinese Remainder Theorem**, constructive. -/
theorem crt2 {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (hco : Nat.gcd m n = 1) (r s : Nat) :
    ∃ a : Nat, a % m = r % m ∧ a % n = s % n := by
  obtain ⟨u, v, hc⟩ := bezout_nat m n
  rw [hco] at hc
  rcases hc with hc | hc
  · exact crt2_aux hn hc r s
  · obtain ⟨a, h1, h2⟩ := crt2_aux hm hc s r
    exact ⟨a, h2, h1⟩

-- ============================================================================
-- Section 4: the β-moduli, pairwise coprime
-- ============================================================================

/-- The `i`-th β-modulus: `(i+1)·b + 1`. -/
def modAt (b i : Nat) : Nat := (i + 1) * b + 1

theorem modAt_pos (b i : Nat) : 0 < modAt b i := by
  show 0 < (i + 1) * b + 1
  omega

/-- The β-moduli are pairwise coprime once `b` absorbs the index
    difference. -/
theorem modAt_coprime {b i j : Nat} (_hij : i < j) (hd : (j - i) ∣ b) :
    Nat.gcd (modAt b i) (modAt b j) = 1 := by
  have hgl := Nat.gcd_dvd_left (modAt b i) (modAt b j)
  have hgr := Nat.gcd_dvd_right (modAt b i) (modAt b j)
  have hdiff : modAt b j - modAt b i = (j - i) * b := by
    show ((j + 1) * b + 1) - ((i + 1) * b + 1) = (j - i) * b
    have e1 : (j + 1) * b = j * b + b := by rw [Nat.add_mul]; omega
    have e2 : (i + 1) * b = i * b + b := by rw [Nat.add_mul]; omega
    have e3 : (j - i) * b = j * b - i * b := Nat.sub_mul j i b
    rw [e1, e2, e3]
    omega
  have hgdiff : Nat.gcd (modAt b i) (modAt b j) ∣ (j - i) * b := by
    rw [← hdiff]
    exact Nat.dvd_sub hgr hgl
  have hone : modAt b i - (i + 1) * b = 1 := by
    show ((i + 1) * b + 1) - (i + 1) * b = 1
    omega
  have hgb : Nat.gcd (Nat.gcd (modAt b i) (modAt b j)) b = 1 := by
    apply Nat.dvd_one.mp
    have h1 : Nat.gcd (Nat.gcd (modAt b i) (modAt b j)) b ∣ modAt b i :=
      Nat.dvd_trans (Nat.gcd_dvd_left _ _) hgl
    have h2 : Nat.gcd (Nat.gcd (modAt b i) (modAt b j)) b ∣ (i + 1) * b :=
      Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left b (i + 1))
    have := Nat.dvd_sub h1 h2
    rwa [hone] at this
  rw [Nat.mul_comm] at hgdiff
  have hgji := euclid_coprime hgb hgdiff
  have hgbb : Nat.gcd (modAt b i) (modAt b j) ∣ b := Nat.dvd_trans hgji hd
  apply Nat.dvd_one.mp
  have h2 : Nat.gcd (modAt b i) (modAt b j) ∣ (i + 1) * b :=
    Nat.dvd_trans hgbb (Nat.dvd_mul_left b (i + 1))
  have := Nat.dvd_sub hgl h2
  rwa [hone] at this

-- ============================================================================
-- Section 5: products of moduli, and the n-fold CRT
-- ============================================================================

def prodMods (b : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | o, k + 1 => modAt b o * prodMods b (o + 1) k

theorem prodMods_pos (b : Nat) : ∀ (k o : Nat), 0 < prodMods b o k
  | 0, _ => by show 0 < 1; omega
  | k + 1, o => Nat.mul_pos (modAt_pos b o) (prodMods_pos b k (o + 1))

theorem modAt_dvd_prod (b : Nat) : ∀ (k o i : Nat), i < k →
    modAt b (o + i) ∣ prodMods b o k
  | k + 1, o, 0, _ => by
      show modAt b (o + 0) ∣ modAt b o * prodMods b (o + 1) k
      exact Nat.dvd_mul_right _ _
  | k + 1, o, i + 1, h => by
      have hrec := modAt_dvd_prod b k (o + 1) i (by omega)
      have e : (o + 1) + i = o + (i + 1) := by omega
      rw [e] at hrec
      exact Nat.dvd_trans hrec (Nat.dvd_mul_left _ _)

theorem coprime_prod (b : Nat) : ∀ (k o j : Nat),
    (∀ i, i < k → Nat.gcd (modAt b j) (modAt b (o + i)) = 1) →
    Nat.gcd (modAt b j) (prodMods b o k) = 1
  | 0, o, j, _ => by
      show Nat.gcd (modAt b j) 1 = 1
      exact Nat.gcd_one_right _
  | k + 1, o, j, h => by
      have h1 : Nat.gcd (modAt b o) (modAt b j) = 1 := by
        have h0 := h 0 (by omega)
        rw [Nat.gcd_comm] at h0
        exact h0
      have h2 : Nat.gcd (prodMods b (o + 1) k) (modAt b j) = 1 := by
        have hrec := coprime_prod b k (o + 1) j (fun i hi => by
          have e : (o + 1) + i = o + (i + 1) := by omega
          rw [e]
          exact h (i + 1) (by omega))
        rw [Nat.gcd_comm] at hrec
        exact hrec
      show Nat.gcd (modAt b j) (modAt b o * prodMods b (o + 1) k) = 1
      rw [Nat.gcd_comm]
      exact coprime_mul h1 h2

/-- **The n-fold CRT over the β-moduli**, offset-parametrized. -/
theorem crt_seq (b : Nat) : ∀ (xs : List Nat) (o : Nat),
    (∀ p q, p < q → q < xs.length →
      Nat.gcd (modAt b (o + p)) (modAt b (o + q)) = 1) →
    (∀ i (h : i < xs.length), xs.get ⟨i, h⟩ < modAt b (o + i)) →
    ∃ a, ∀ i (h : i < xs.length), a % modAt b (o + i) = xs.get ⟨i, h⟩
  | [], _, _, _ => ⟨0, fun i h => absurd (show i < 0 from h) (by omega)⟩
  | x :: ys, o, hcop, hlt => by
      obtain ⟨a₁, ha₁⟩ := crt_seq b ys (o + 1)
        (fun p q hpq hq => by
          have e1 : (o + 1) + p = o + (p + 1) := by omega
          have e2 : (o + 1) + q = o + (q + 1) := by omega
          rw [e1, e2]
          exact hcop (p + 1) (q + 1) (by omega)
            (by show q + 1 < ys.length + 1; omega))
        (fun i h => by
          have e : (o + 1) + i = o + (i + 1) := by omega
          rw [e]
          exact hlt (i + 1) (by show i + 1 < ys.length + 1; omega))
      have hpos : 0 < prodMods b (o + 1) ys.length :=
        prodMods_pos b ys.length (o + 1)
      have hcopr : Nat.gcd (modAt b o) (prodMods b (o + 1) ys.length) = 1 := by
        apply coprime_prod b ys.length (o + 1) o
        intro i hi
        have e : (o + 1) + i = o + (i + 1) := by omega
        rw [e]
        exact hcop 0 (i + 1) (by omega)
          (by show i + 1 < ys.length + 1; omega)
      obtain ⟨a, ham, han⟩ := crt2 (modAt_pos b o) hpos hcopr x a₁
      refine ⟨a, ?_⟩
      intro i h
      cases i with
      | zero =>
          show a % modAt b o = x
          rw [ham]
          exact Nat.mod_eq_of_lt
            (hlt 0 (by show 0 < ys.length + 1; omega))
      | succ i =>
          show a % modAt b (o + (i + 1)) = ys.get ⟨i, by
            have h' : i + 1 < ys.length + 1 := h
            omega⟩
          have e : o + (i + 1) = (o + 1) + i := by omega
          rw [e]
          have h' : i + 1 < ys.length + 1 := h
          have hdvd : modAt b ((o + 1) + i) ∣ prodMods b (o + 1) ys.length :=
            modAt_dvd_prod b ys.length (o + 1) i (by omega)
          calc a % modAt b ((o + 1) + i)
              = a % prodMods b (o + 1) ys.length % modAt b ((o + 1) + i) :=
                (Nat.mod_mod_of_dvd a hdvd).symm
            _ = a₁ % prodMods b (o + 1) ys.length % modAt b ((o + 1) + i) := by
                rw [han]
            _ = a₁ % modAt b ((o + 1) + i) := Nat.mod_mod_of_dvd a₁ hdvd
            _ = ys.get ⟨i, by omega⟩ := ha₁ i (by omega)

-- ============================================================================
-- Section 6: ⭐⭐ the β-existence lemma
-- ============================================================================

def listMaxN (xs : List Nat) : Nat := xs.foldr Nat.max 0

theorem le_listMaxN : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ listMaxN xs
  | [], _, h => absurd h (by intro hc; cases hc)
  | y :: ys, x, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_listMaxN ys x h') (Nat.le_max_right _ _)

/-- ⭐⭐ **The β-existence lemma**: every finite sequence of naturals
    is β-coded — with `b := (|xs| + max xs)!` the moduli are pairwise
    coprime and dominate the entries, and the n-fold CRT delivers
    `a`. -/
theorem beta_exists (xs : List Nat) :
    ∃ a b : Nat, ∀ i (h : i < xs.length), betaFn a b i = xs.get ⟨i, h⟩ := by
  obtain ⟨a, ha⟩ := crt_seq (factN (xs.length + listMaxN xs)) xs 0
    (fun p q hpq hq => by
      have e1 : (0 : Nat) + p = p := Nat.zero_add p
      have e2 : (0 : Nat) + q = q := Nat.zero_add q
      rw [e1, e2]
      exact modAt_coprime hpq
        (dvd_factN _ (q - p) (by omega) (by omega)))
    (fun i h => by
      have e : (0 : Nat) + i = i := Nat.zero_add i
      rw [e]
      have h1 : xs.get ⟨i, h⟩ ≤ listMaxN xs :=
        le_listMaxN xs _ (xs.get_mem _)
      have h2 : xs.length + listMaxN xs ≤
          factN (xs.length + listMaxN xs) := self_le_factN _
      have h3 : factN (xs.length + listMaxN xs) ≤
          (i + 1) * factN (xs.length + listMaxN xs) :=
        Nat.le_mul_of_pos_left _ (by omega)
      show xs.get ⟨i, h⟩ < (i + 1) * factN (xs.length + listMaxN xs) + 1
      omega)
  refine ⟨a, factN (xs.length + listMaxN xs), ?_⟩
  intro i h
  have e : (0 : Nat) + i = i := Nat.zero_add i
  have := ha i h
  rw [e] at this
  exact this

/-- The same fact through the formula: the definable β reaches every
    finite sequence. -/
theorem dbeta_captures (xs : List Nat) :
    ∃ a b : Nat, ∀ i (h : i < xs.length), ∀ ρ : Nat → Nat,
      (dbeta (PATerm.numeral a) (PATerm.numeral b) (PATerm.numeral i)
        (PATerm.numeral (xs.get ⟨i, h⟩))).evalE ρ := by
  obtain ⟨a, b, hab⟩ := beta_exists xs
  refine ⟨a, b, fun i h ρ => ?_⟩
  apply (dbeta_evalE _ _ _ _ ρ).mpr
  have ea : (PATerm.numeral a).evalE ρ = a := by
    rw [closed_evalE _ (numeral_closed a) ρ, PATerm.numeral_eval a]
  have eb : (PATerm.numeral b).evalE ρ = b := by
    rw [closed_evalE _ (numeral_closed b) ρ, PATerm.numeral_eval b]
  have ei : (PATerm.numeral i).evalE ρ = i := by
    rw [closed_evalE _ (numeral_closed i) ρ, PATerm.numeral_eval i]
  have ex : (PATerm.numeral (xs.get ⟨i, h⟩)).evalE ρ = xs.get ⟨i, h⟩ := by
    rw [closed_evalE _ (numeral_closed _) ρ, PATerm.numeral_eval _]
  rw [ea, eb, ei, ex]
  exact (hab i h).symm

end PNP.Meta.PA
