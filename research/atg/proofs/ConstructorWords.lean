import Std

/-! Actual standard binary constructor words, with the outermost (last
appended) bit first. These are natural-number identities, not a PV model. -/
namespace ATG.ConstructorWords

def bit (b : Bool) (n : Nat) : Nat :=
  2*n + if b then 1 else 0

def word : List Bool → Nat → Nat
  | [], n => n
  | b :: bs, n => bit b (word bs n)

theorem bit_injective {b c : Bool} {m n : Nat}
    (h : bit b m = bit c n) : b = c ∧ m = n := by
  cases b <;> cases c <;> simp [bit] at h ⊢ <;> omega

theorem word_append (u v : List Bool) (n : Nat) :
    word (u ++ v) n = word u (word v n) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [word, ih]

theorem word_injective (u : List Bool) {m n : Nat}
    (h : word u m = word u n) : m = n := by
  induction u with
  | nil => exact h
  | cons b u ih =>
    exact ih (bit_injective h).2

/-- Exact decision rule for a single relative constructor equation when
the left word is shorter: outer bits must agree; the remaining inner word
is applied to the right base. No assumption of positive base is needed. -/
theorem aligned_iff (u v : List Bool) (m n : Nat)
    (hlen : u.length ≤ v.length) :
    word u m = word v n ↔ ∃ r, v = u ++ r ∧ m = word r n := by
  induction u generalizing v with
  | nil =>
    simp [word]
  | cons b u ih =>
    cases v with
    | nil => simp at hlen
    | cons c v =>
      have hl : u.length ≤ v.length := by simpa using hlen
      constructor
      · intro h
        have hh := bit_injective h
        obtain ⟨r, hr, hm⟩ := (ih v hl).mp hh.2
        exact ⟨r, by simp [hr, hh.1], hm⟩
      · rintro ⟨r, hr, hm⟩
        simp at hr
        rcases hr with ⟨hbc, hvr⟩
        subst c
        subst v
        exact congrArg (bit b) ((ih (u ++ r) (by simp)).mpr ⟨r, rfl, hm⟩)

/-- Every constructor path is nonzero on a positive base. -/
theorem bit_positive (b : Bool) {n : Nat} (h : 0 < n) : 0 < bit b n := by
  cases b <;> simp [bit] <;> omega

theorem word_positive (u : List Bool) {n : Nat} (h : 0 < n) :
    0 < word u n := by
  induction u with
  | nil => exact h
  | cons b u ih => exact bit_positive b ih

/-- Exact bit-length increment for each positive binary constructor. -/
theorem bit_log2 (b : Bool) {n : Nat} (h : 0 < n) :
    (bit b n).log2 = n.log2 + 1 := by
  have hr := (Nat.log2_eq_iff (n := n) (k := n.log2) (by omega)).mp rfl
  apply (Nat.log2_eq_iff (n := bit b n) (k := n.log2 + 1)
    (by have := bit_positive b h; omega)).mpr
  constructor
  · rw [Nat.pow_succ]
    cases b <;> simp [bit] <;> omega
  · rw [Nat.pow_succ]
    cases b <;> simp [bit] <;> omega

theorem word_log2 (u : List Bool) {n : Nat} (h : 0 < n) :
    (word u n).log2 = n.log2 + u.length := by
  induction u with
  | nil => simp [word]
  | cons b u ih =>
    change (bit b (word u n)).log2 = _
    rw [bit_log2 b (word_positive u h), ih]
    simp [Nat.add_assoc]

/-- Exact log-depth potential for every edge in a graph of positive bases
constrained by relative word equations. -/
theorem edge_offset (u v : List Bool) {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (h : word u m = word v n) :
    (m.log2 : Int) - (n.log2 : Int) = (v.length : Int) - (u.length : Int) := by
  have h' := congrArg Nat.log2 h
  rw [word_log2 u hm, word_log2 v hn] at h'
  omega

theorem no_distinct_self_equation (u v : List Bool) {n : Nat}
    (hpos : 0 < n) (h : word u n = word v n) : u = v := by
  have hh := edge_offset u v hpos hpos h
  have hl : u.length = v.length := by omega
  obtain ⟨r, hr, _⟩ := (aligned_iff u v n n (by omega)).mp h
  have hrl : r.length = 0 := by rw [hr, List.length_append] at hl; omega
  have hrn : r = [] := List.length_eq_zero_iff.mp hrl
  simpa [hrn] using hr.symm

/-- An oriented chain of actual positive-base constructor equations.
Every edge records its actual two words and its next base. -/
structure Edge where
  left : List Bool
  right : List Bool
  next : Nat

def validChain : Nat → List Edge → Nat → Prop
  | n, [], z => n = z ∧ 0 < n
  | n, e :: es, z =>
    0 < n ∧ 0 < e.next ∧ word e.left n = word e.right e.next ∧
      validChain e.next es z

def offsets : List Edge → Int
  | [] => 0
  | e :: es => (e.right.length : Int) - (e.left.length : Int) + offsets es

/-- Actual local equations imply the signed edge weights telescope. -/
theorem path_offsets (es : List Edge) (m n : Nat)
    (h : validChain m es n) :
    offsets es = (m.log2 : Int) - (n.log2 : Int) := by
  induction es generalizing m with
  | nil =>
    obtain ⟨rfl, _⟩ := h
    simp [offsets]
  | cons e es ih =>
    obtain ⟨hm, he, heq, hh⟩ := h
    have hstep := edge_offset e.left e.right hm he heq
    have htail := ih e.next hh
    simp only [offsets]
    omega

/-- A nonzero signed offset cycle is an actual inconsistent subfragment. -/
theorem nonzero_cycle_unsat (es : List Edge) (m : Nat)
    (h : offsets es ≠ 0) : ¬ validChain m es m := by
  intro hc
  have hsum := path_offsets es m m hc
  omega

#print axioms bit_injective
#print axioms aligned_iff
#print axioms word_log2
#print axioms edge_offset
#print axioms no_distinct_self_equation
#print axioms nonzero_cycle_unsat
end ATG.ConstructorWords
