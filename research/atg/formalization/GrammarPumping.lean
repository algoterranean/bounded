import GrammarRecords
import Mathlib.Data.Finset.Card

/-! Standard CNF non-context-freeness of the unary powers-of-two language.
The proof uses actual typed finite parse trees and pumps a repeated
variable on a longest root-to-leaf path. No CFL theorem is assumed. -/
namespace ATG.GrammarPumping
open ATG.GrammarRecords

inductive Tree (rules : List Rule) : Nat → Type where
  | leaf {a : Nat} {b : Bool} : Rule.terminal a b ∈ rules → Tree rules a
  | branch {a b c : Nat} : Rule.binary a b c ∈ rules →
      Tree rules b → Tree rules c → Tree rules a

def Tree.word {rules : List Rule} {a : Nat} : Tree rules a → List Bool
  | @Tree.leaf _ _ b _ => [b]
  | .branch _ l r => l.word ++ r.word

def Tree.size {rules : List Rule} {a : Nat} : Tree rules a → Nat
  | .leaf _ => 1
  | .branch _ l r => l.size + r.size

def Tree.path {rules : List Rule} {a : Nat} : Tree rules a → List Nat
  | .leaf _ => [a]
  | .branch _ l r => a :: if l.path.length ≥ r.path.length then l.path else r.path

theorem Tree.size_pos {rules : List Rule} {a : Nat} (t : Tree rules a) : 0<t.size := by
  induction t <;> simp_all [Tree.size] <;> omega

theorem Tree.word_length {rules : List Rule} {a : Nat} (t : Tree rules a) :
    t.word.length=t.size := by
  induction t <;> simp_all [Tree.word,Tree.size]

theorem Tree.toDerive {rules : List Rule} {a : Nat} (t : Tree rules a) :
    Derive rules a t.word := by
  induction t with
  | leaf hr => exact Derive.leaf hr
  | branch hr _ _ ih1 ih2 => exact Derive.branch hr ih1 ih2

theorem fromDerive {rules : List Rule} {a : Nat} {w : List Bool} (h : Derive rules a w) :
    ∃ t : Tree rules a, t.word=w := by
  induction h with
  | leaf hr => exact ⟨.leaf hr,rfl⟩
  | branch hr _ _ ih1 ih2 =>
    obtain ⟨l,rfl⟩ := ih1
    obtain ⟨r,rfl⟩ := ih2
    exact ⟨.branch hr l r,rfl⟩

theorem Tree.path_bound {rules : List Rule} {a : Nat} (t : Tree rules a) :
    t.size ≤ 2^t.path.length := by
  induction t with
  | leaf => simp [Tree.size,Tree.path]
  | branch hr l r ihl ihr =>
    simp only [Tree.path,Tree.size,List.length_cons]
    split
    · rename_i h
      have h' := Nat.pow_le_pow_right (by decide : 0<2) h
      rw [Nat.pow_succ]
      omega
    · rename_i h
      have h' := Nat.pow_le_pow_right (by decide : 0<2) (show l.path.length≤r.path.length by omega)
      rw [Nat.pow_succ]
      omega

theorem Tree.path_valid {rules : List Rule} {q a : Nat} (t : Tree rules a)
    (hv : ∀ r∈rules,ValidRule q r) :
    ∀ b∈t.path,b<q := by
  induction t with
  | @leaf a c hr =>
    have h := hv _ hr
    simp [Tree.path,ValidRule] at *
    exact h
  | @branch a b c hr l r ihl ihr =>
    have h := hv _ hr
    change a<q ∧ b<q ∧ c<q at h
    intro d hd
    simp only [Tree.path,List.mem_cons] at hd
    rcases hd with rfl|hd
    · exact h.1
    · split at hd
      · exact ihl d hd
      · exact ihr d hd

/-- Every occurrence on the designated path gives a context admitting
any replacement with that variable. Its additive length cost is strictly
smaller than the original tree's length (the removed subtree was nonempty). -/
theorem Tree.replace_on_path {rules : List Rule} {a : Nat} (t : Tree rules a) :
    ∀ b∈t.path, ∃ d<t.size, ∀ v : Tree rules b,
      ∃ u : Tree rules a, u.size=v.size+d := by
  induction t with
  | @leaf a c hr =>
    intro b hb
    simp only [Tree.path,List.mem_singleton] at hb
    subst b
    exact ⟨0,by simp [Tree.size],fun v=>⟨v,by simp⟩⟩
  | @branch a b c hr l r ihl ihr =>
    intro e he
    simp only [Tree.path,List.mem_cons] at he
    rcases he with rfl|he
    · exact ⟨0,Tree.size_pos _,fun v=>⟨v,by simp⟩⟩
    · split at he
      · obtain ⟨d,hd,hrep⟩ := ihl e he
        refine ⟨d+r.size,by simp only [Tree.size]; omega,?_⟩
        intro v
        obtain ⟨u,hu⟩ := hrep v
        exact ⟨.branch hr u r,by simp only [Tree.size,hu]; omega⟩
      · obtain ⟨d,hd,hrep⟩ := ihr e he
        refine ⟨l.size+d,by simp only [Tree.size]; omega,?_⟩
        intro v
        obtain ⟨u,hu⟩ := hrep v
        exact ⟨.branch hr l u,by simp only [Tree.size,hu]; omega⟩

/-- Actual pumping with strict size increase smaller than the original
tree length. A repeat crossing the root uses the original subtree as the
replacement; a deeper repeat is propagated into the appropriate child. -/
theorem Tree.repeat_pump {rules : List Rule} {a : Nat} (t : Tree rules a)
    (h : ¬t.path.Nodup) :
    ∃ u : Tree rules a,t.size<u.size ∧ u.size<2*t.size := by
  induction t with
  | leaf => simp [Tree.path] at h
  | @branch a b c hr l r ihl ihr =>
    simp only [Tree.path,List.nodup_cons,not_and_or,not_not] at h
    have hlp := l.size_pos
    have hrp := r.size_pos
    split at h
    · rcases h with hm|hn
      · obtain ⟨d,hd,hrep⟩ := l.replace_on_path a hm
        obtain ⟨u,hu⟩ := hrep (.branch hr l r)
        refine ⟨.branch hr u r,?_⟩
        simp only [Tree.size] at hu ⊢
        omega
      · obtain ⟨u,hu,hup⟩ := ihl hn
        refine ⟨.branch hr u r,?_⟩
        simp only [Tree.size]
        omega
    · rcases h with hm|hn
      · obtain ⟨d,hd,hrep⟩ := r.replace_on_path a hm
        obtain ⟨u,hu⟩ := hrep (.branch hr l r)
        refine ⟨.branch hr l u,?_⟩
        simp only [Tree.size] at hu ⊢
        omega
      · obtain ⟨u,hu,hup⟩ := ihr hn
        refine ⟨.branch hr l u,?_⟩
        simp only [Tree.size]
        omega

theorem Tree.long_pump {rules : List Rule} {q a : Nat} (t : Tree rules a)
    (hv : ∀ r∈rules,ValidRule q r) (h : 2^q<t.size) :
    ∃ u : Tree rules a,t.size<u.size ∧ u.size<2*t.size := by
  apply t.repeat_pump
  intro hn
  have hsub : t.path.toFinset ⊆ Finset.range q := by
    intro b hb
    exact Finset.mem_range.mpr (t.path_valid hv b (List.mem_toFinset.mp hb))
  have hlen : t.path.length≤q := by
    simpa [List.toFinset_card_of_nodup hn] using Finset.card_le_card hsub
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) hlen
  exact (Nat.not_lt_of_ge (t.path_bound.trans hpow)) h

theorem no_power_between_double (k n : Nat) (h1 : 2^k<n) (h2 : n<2^(k+1)) :
    ¬∃ j : Nat,n=2^j := by
  rintro ⟨j,rfl⟩
  by_cases hj : j≤k
  · have h := Nat.pow_le_pow_right (by decide : 0<2) hj
    omega
  · have h := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
    omega

/-- For every ordinary finite well-formed CNF rule list, some standard word
has language membership different from unary powers of two. The epsilon
production is irrelevant because both tested words are nonempty. -/
theorem power_language_not_cnf (q : Nat) (rules : List Rule)
    (hv : ∀ r∈rules,ValidRule q r) :
    ∃ w : List Bool, ¬(Derive rules 0 w ↔ ∃ k : Nat,w=List.replicate (2^k) false) := by
  classical
  by_contra h
  push_neg at h
  let k := q+1
  let w := List.replicate (2^k) false
  have hd := (h w).mpr ⟨k,rfl⟩
  obtain ⟨t,ht⟩ := fromDerive hd
  have hsize : t.size=2^k := by rw [← t.word_length,ht]; simp [w]
  have hp : 2^q<t.size := by rw [hsize]; exact Nat.pow_lt_pow_right (by decide) (by simp [k])
  obtain ⟨u,hu,hup⟩ := t.long_pump hv hp
  obtain ⟨j,hj⟩ := (h u.word).mp u.toDerive
  have hj' := congrArg List.length hj
  rw [u.word_length,List.length_replicate] at hj'
  have h1 : 2^k<u.size := by omega
  have h2 : u.size<2^(k+1) := by rw [Nat.pow_succ]; omega
  exact (no_power_between_double k u.size h1 h2) ⟨j,hj'⟩

theorem power_language_nonempty_error (q : Nat) (rules : List Rule)
    (hv : ∀ r∈rules,ValidRule q r) :
    ∃ w : List Bool, 0<w.length ∧
      ¬(Derive rules 0 w ↔ ∃ k : Nat,w=List.replicate (2^k) false) := by
  obtain ⟨w,h⟩ := power_language_not_cnf q rules hv
  refine ⟨w,?_,h⟩
  by_contra hn
  have hw : w=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst w
  apply h
  constructor
  · intro hd
    obtain ⟨t,ht⟩ := fromDerive hd
    have hp := t.size_pos
    rw [← t.word_length,ht] at hp
    simp at hp
  · rintro ⟨k,hk⟩
    have hh := congrArg List.length hk
    simp at hh
    have hpos := Nat.two_pow_pos k
    omega

#print axioms power_language_nonempty_error
#print axioms Tree.size_pos
#print axioms Tree.word_length
#print axioms Tree.toDerive
#print axioms fromDerive
#print axioms Tree.path_bound
#print axioms Tree.path_valid
#print axioms Tree.replace_on_path
#print axioms Tree.repeat_pump
#print axioms Tree.long_pump
#print axioms no_power_between_double
#print axioms power_language_not_cnf
end ATG.GrammarPumping
