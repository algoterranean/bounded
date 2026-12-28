import Lean
namespace RobustWindow1121

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
def litVal (a : Nat → Bool) (l : Lit) : Bool := a l.1 == l.2
def clauseVal (a : Nat → Bool) (c : Clause) : Bool := c.any (litVal a)
def cnfVal (a : Nat → Bool) (f : CNF) : Bool := f.all (clauseVal a)
def taut : Clause := [(1, true), (1, false)]
def paddedCNF (f : CNF) : Nat → CNF
  | 0 => f
  | r+1 => paddedCNF f r ++ [taut]

theorem taut_true (a : Nat → Bool) : clauseVal a taut = true := by
  cases h : a 1 <;> simp [clauseVal, taut, litVal, h]

theorem append_taut (a : Nat → Bool) (f : CNF) :
    cnfVal a (f ++ [taut]) = cnfVal a f := by
  simp [cnfVal, List.all_append, taut_true]

theorem padding_preserves_truth (a : Nat → Bool) (f : CNF) (r : Nat) :
    cnfVal a (paddedCNF f r) = cnfVal a f := by
  induction r with
  | zero => rfl
  | succ r ih => rw [paddedCNF, append_taut, ih]

theorem padding_preserves_sat (f : CNF) (r : Nat) :
    (∃ a : Nat → Bool, cnfVal a (paddedCNF f r) = true) ↔
    (∃ a : Nat → Bool, cnfVal a f = true) := by
  simp only [padding_preserves_truth]

-- Exact raw six-token Paper II syntax; positive and negative x_1 in one clause.
def tautBits : List Bool :=
  [false,false,false,  false,true,false,  true,false,false,  true,false,true,
   false,true,true,  true,false,false,  true,false,true,  false,false,true]
def padRaw (s : List Bool) : Nat → List Bool
  | 0 => s
  | r+1 => padRaw s r ++ tautBits

def encodeLit (l : Lit) : List Bool :=
  (if l.2 then [false,true,false] else [false,true,true]) ++
    (List.replicate l.1 [true,false,false]).flatten ++ [true,false,true]
def encodeClause (c : Clause) : List Bool :=
  [false,false,false] ++ c.flatMap encodeLit ++ [false,false,true]
def encodeCNF (f : CNF) : List Bool := f.flatMap encodeClause

theorem taut_code : encodeClause taut = tautBits := rfl

theorem encode_padding (f : CNF) (r : Nat) :
    encodeCNF (paddedCNF f r) = padRaw (encodeCNF f) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [paddedCNF, padRaw, encodeCNF, List.flatMap_append, taut_code] at *
    exact ih

theorem taut_bits_length : tautBits.length = 24 := rfl
theorem padding_length (s : List Bool) (r : Nat) :
    (padRaw s r).length = s.length + 24*r := by
  induction r with
  | zero => simp [padRaw]
  | succ r ih =>
    rw [padRaw, List.length_append, ih, taut_bits_length]
    omega

def repeats (n m : Nat) : Nat := (m-n+23)/24
theorem raw_padding_range (s : List Bool) (m : Nat) :
    max m s.length ≤ (padRaw s (repeats s.length m)).length ∧
    (padRaw s (repeats s.length m)).length < max m s.length + 24 := by
  rw [padding_length]
  unfold repeats
  omega

theorem pow_mul_bound {a b m k l : Nat}
    (ha : a ≤ m^k) (hb : b ≤ m^l) : a*b ≤ m^(k+l) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

theorem pow_add_bound {a b m k l : Nat} (hm : 2 ≤ m)
    (ha : a ≤ m^k) (hb : b ≤ m^l) : a+b ≤ m^(max k l+1) := by
  have ak : m^k ≤ m^(max k l) := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have bl : m^l ≤ m^(max k l) := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have h : a+b ≤ 2*m^(max k l) := by omega
  rw [Nat.pow_succ]
  exact Nat.le_trans h (by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hm)

theorem nat_le_two_pow (m : Nat) : m ≤ 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    have hp : 0 < 2^m := Nat.pow_pos (by decide)
    omega

-- Degree m² is an ordinary unary-measured element of the polynomial cut.
-- This avoids any unformalized asymptotic comparison m^r < 2^m.
theorem literal_clock_from_poly {m r n t : Nat}
    (hr : r ≤ m) (ht : t ≤ m^r) : t ≤ (n+2)^(m*m) := by
  calc
    t ≤ m^r := ht
    _ ≤ (2^m)^r := Nat.pow_le_pow_left (nat_le_two_pow m) r
    _ = 2^(m*r) := (Nat.pow_mul 2 m r).symm
    _ ≤ 2^(m*m) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr)
    _ ≤ (n+2)^(m*m) := Nat.pow_le_pow_left (by omega) _

-- If the local runtime exponents grow only linearly with the scale,
-- adjacent-scale bounds give one uniform polynomial in m+n.
theorem linear_scale_bound {m n a b j : Nat} (h : m^j ≤ n) :
    m^(a*(j+1)+b) ≤ (m+n)^(2*a+b) := by
  have he : a*(j+1)+b = j*a+(a+b) := by
    rw [Nat.mul_add, Nat.mul_comm a j]
    omega
  rw [he, Nat.pow_add, Nat.pow_mul]
  have h1 : (m^j)^a ≤ (m+n)^a :=
    Nat.pow_le_pow_left (Nat.le_trans h (by omega)) a
  have h2 : m^(a+b) ≤ (m+n)^(a+b) :=
    Nat.pow_le_pow_left (by omega) (a+b)
  apply Nat.le_trans (Nat.mul_le_mul h1 h2)
  rw [←Nat.pow_add]
  have he' : a+(a+b) = 2*a+b := by omega
  rw [he']
  exact Nat.le_refl _

theorem base_scale_bound {m n a b : Nat} (hm : 1 ≤ m) :
    m^(a+b) ≤ (m+n)^(2*a+b) := by
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_right m n) (a+b))
  exact Nat.pow_le_pow_right (by omega) (by omega)

-- Abstract finite-window criterion. The model-theoretic ultraproduct
-- construction and native compiler are separate mathematical steps.
variable {F A : Type}
def Prefix (len : F → Nat) (correct : A → F → Prop)
    (time : A → F → Nat) (m k r : Nat) (a : A) : Prop :=
  ∀ f, len f ≤ m^k → correct a f ∧ time a f ≤ m^r

theorem prefix_restrict {len : F → Nat} {correct : A → F → Prop}
    {time : A → F → Nat} {m k l r : Nat} {a : A}
    (hm : 1 ≤ m) (hkl : k ≤ l)
    (h : Prefix len correct time m l r a) : Prefix len correct time m k r a := by
  intro f hf
  exact h f (Nat.le_trans hf (Nat.pow_le_pow_right hm hkl))

theorem prefix_clock {len : F → Nat} {correct : A → F → Prop}
    {time : A → F → Nat} {m k r : Nat} {a : A} (hr : r ≤ m)
    (h : Prefix len correct time m k r a) :
    ∀ f, len f ≤ m^k → correct a f ∧ time a f ≤ (len f+2)^(m*m) := by
  intro f hf
  obtain ⟨hc, ht⟩ := h f hf
  exact ⟨hc, literal_clock_from_poly hr ht⟩

-- Pull back an input to a correctness window via truth-preserving padding.
theorem window_pullback {len : F → Nat} {truth : F → Bool}
    {solve : F → Bool} {pad : F → F} {lo hi : Nat}
    (window : ∀ f, lo ≤ len f → len f ≤ hi → solve f = truth f)
    (Preserve : ∀ f, truth (pad f) = truth f)
    (hLo : ∀ f, lo ≤ len (pad f))
    (hHi : ∀ f, len f ≤ hi → len (pad f) ≤ hi) :
    ∀ f, len f ≤ hi → solve (pad f) = truth f := by
  intro f hf
  rw [window _ (hLo f) (hHi f hf), Preserve]

-- Finite prefix lower-bound contraposition (abstract max selector).
theorem max_bound_all {time : A → F → Nat} {a : A} {S : F → Prop}
    {fmax : F} {b : Nat}
    (hmax : ∀ f, S f → time a f ≤ time a fmax)
    (hbound : time a fmax ≤ b) :
    ∀ f, S f → time a f ≤ b := by
  intro f hf
  exact Nat.le_trans (hmax f hf) hbound

-- A finite portfolio of verified search functions permits a pointwise
-- recovery: the selected witness in the portfolio is genuinely correct.
theorem portfolio_correct {W : Type} {V : F → W → Prop}
    (fs : List (F → W))
    (h : ∃ g, g ∈ fs ∧ ∀ f b, V f b → V f (g f))
    (f : F) (b : W) (hb : V f b) :
    ∃ g, g ∈ fs ∧ V f (g f) := by
  obtain ⟨g,hg,hc⟩ := h
  exact ⟨g,hg,hc f b hb⟩

#print axioms taut_true
#print axioms append_taut
#print axioms padding_preserves_truth
#print axioms padding_preserves_sat
#print axioms taut_code
#print axioms encode_padding
#print axioms taut_bits_length
#print axioms padding_length
#print axioms raw_padding_range
#print axioms pow_mul_bound
#print axioms pow_add_bound
#print axioms nat_le_two_pow
#print axioms literal_clock_from_poly
#print axioms linear_scale_bound
#print axioms base_scale_bound
#print axioms prefix_restrict
#print axioms prefix_clock
#print axioms window_pullback
#print axioms max_bound_all
#print axioms portfolio_correct
end RobustWindow1121
