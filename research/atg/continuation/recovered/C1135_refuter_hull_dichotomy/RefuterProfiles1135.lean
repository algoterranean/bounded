import Lean
namespace RefuterProfiles1135

-- Literal native CNF tokens: open, sign, unary name stroke, end-name,
-- close. Two equal-length tautologies on variable 0.
def block (b : Bool) : List Nat :=
  if b then [0,2,4,5,3,4,5,1] else [0,3,4,5,2,4,5,1]

theorem block_length (b : Bool) : (block b).length = 8 := by cases b <;> decide
theorem block_injective : Function.Injective block := by
  intro a b h
  cases a <;> cases b <;> simp [block] at h <;> rfl

def pads : List Bool → List Nat
  | [] => []
  | b::bs => block b ++ pads bs

theorem pads_length (bs : List Bool) : (pads bs).length = 8*bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pads, block_length, ih]; omega

theorem take_block (b : Bool) (xs : List Nat) :
    (block b ++ xs).take 8 = block b := by
  cases b <;> simp [block]

theorem drop_block (b : Bool) (xs : List Nat) :
    (block b ++ xs).drop 8 = xs := by
  cases b <;> simp [block]

theorem pads_injective : Function.Injective pads := by
  intro a
  induction a with
  | nil =>
    intro b h
    have hlen:= congrArg List.length h
    rw [pads_length,pads_length] at hlen
    have hz:b.length=0:=by simp at hlen;omega
    exact (List.length_eq_zero_iff.mp hz).symm
  | cons x xs ih =>
    intro b h
    cases b with
    | nil =>
      have hlen:=congrArg List.length h
      rw [pads_length,pads_length] at hlen
      simp at hlen; omega
    | cons y ys =>
      change block x ++ pads xs = block y ++ pads ys at h
      have hb:=congrArg (List.take 8) h
      rw [take_block,take_block] at hb
      have hxy:=block_injective hb
      have hs:=congrArg (List.drop 8) h
      rw [drop_block,drop_block] at hs
      rw [hxy,ih hs]

def padded (F : List Nat) (bs : List Bool) := F ++ pads bs
theorem padded_length (F : List Nat) (bs : List Bool) :
    (padded F bs).length = F.length+8*bs.length := by simp [padded,pads_length]
theorem padded_injective (F : List Nat) : Function.Injective (padded F) := by
  intro a b h
  apply pads_injective
  exact List.append_cancel_left h

def satBlock (v : Bool) (b : Bool) : Bool :=
  if b then (v || !v) else (!v || v)
theorem satBlock_true (v b : Bool) : satBlock v b = true := by
  cases v <;> cases b <;> decide
theorem all_pads_true (v : Bool) (bs : List Bool) :
    bs.all (satBlock v) = true := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.all_cons,satBlock_true,ih]

-- A single bad input certificate can be selected from a finite list
-- by its decidable predicate; no SAT solving is used by the selector.
def pick {W : Type} (ok : W → Bool) : List W → Option W
  | [] => none
  | w::ws => if ok w then some w else pick ok ws

theorem pick_sound {W : Type} (ok : W → Bool) (ws : List W) (w : W)
    (h : pick ok ws = some w) : w ∈ ws ∧ ok w = true := by
  induction ws with
  | nil => simp [pick] at h
  | cons x xs ih =>
    simp only [pick] at h
    by_cases hx : ok x = true
    · simp [hx] at h
      subst w
      exact ⟨by simp,hx⟩
    · simp [hx] at h
      obtain ⟨hm,hw⟩ := ih h
      exact ⟨by simp [hm],hw⟩

theorem pick_complete {W : Type} (ok : W → Bool) (ws : List W)
    (h : ∃ w, w ∈ ws ∧ ok w = true) : ∃ w, pick ok ws = some w := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : ok x = true
    · exact ⟨x,by simp [pick,hx]⟩
    · obtain ⟨w,hw,ht⟩ := h
      have hmem : w ∈ xs := by
        have hor := List.mem_cons.mp hw
        rcases hor with hEq|hIn
        · subst w; contradiction
        · exact hIn
      obtain ⟨v,hv⟩ := ih ⟨w,hmem,ht⟩
      exact ⟨v,by simp [pick,hx,hv]⟩

theorem no_pick_iff {W : Type} (ok : W → Bool) (ws : List W) :
    pick ok ws = none ↔ ∀ w, w ∈ ws → ok w = false := by
  constructor
  · intro h w hm
    cases hw : ok w with
    | false => rfl
    | true =>
      obtain ⟨u,hu⟩ := pick_complete ok ws ⟨w,hm,hw⟩
      rw [h] at hu
      contradiction
  · intro h
    cases hp : pick ok ws with
    | none => rfl
    | some w =>
      obtain ⟨hm,ht⟩ := pick_sound ok ws w hp
      rw [h w hm] at ht
      contradiction

-- Pure logical core of the length/hardness dichotomy. The hypothesis
-- collapse abstracts exactly the TFNP-to-FP implication for this relation.
theorem no_refuter_forces_length_escape
    {E W : Type} (bad : E → W → Prop) (l : E → Nat) (size : W → Nat)
    (refuter : Prop)
    (collapse : (∃ p : Nat → Nat, ∀ e, ∃ w, bad e w ∧ size w ≤ p (l e)) → refuter)
    (hno : ¬refuter) (p : Nat → Nat) :
    ∃ e, ∀ w, bad e w → p (l e) < size w := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hno
  apply collapse
  refine ⟨p,?_⟩
  intro e
  apply Classical.byContradiction
  intro hnone
  apply hn
  refine ⟨e,?_⟩
  intro w hw
  by_cases hle:size w ≤ p (l e)
  · exact False.elim (hnone ⟨w,hw,hle⟩)
  · omega

-- The negation of an arbitrarily long all-easy interval means that
-- each sufficiently large polynomial stretch contains a hard length.
theorem no_robust_windows (easy : Nat → Prop)
    (h : ¬ ∀ k M : Nat, ∃ m, M ≤ m ∧ ∀ n, m ≤ n → n ≤ m^k → easy n) :
    ∃ k M : Nat, ∀ m, M ≤ m → ∃ n, m ≤ n ∧ n ≤ m^k ∧ ¬easy n := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro k M
  apply Classical.byContradiction
  intro hnone
  apply hn
  refine ⟨k,M,?_⟩
  intro m hm
  apply Classical.byContradiction
  intro hno
  apply hnone
  refine ⟨m,hm,?_⟩
  intro n hmn hnm
  apply Classical.byContradiction
  intro hbad
  exact hno ⟨n,hmn,hnm,hbad⟩

-- Fixed native degree and code length <= input length allow a uniform
-- polynomial circuit-simulation size bound (the simulator itself is
-- an external standard theorem).
theorem simulation_size_bound (m n s c : Nat) (hm : m ≤ n) (hs : 1 ≤ s) :
    (m+n+(n+2)^s+2)^c ≤ (n+2)^((s+2)*c) := by
  have hb : 1 ≤ n+2 := by omega
  have hp : n+2 ≤ (n+2)^s := by
    simpa using (Nat.pow_le_pow_right hb hs)
  have h1 : m+n+(n+2)^s+2 ≤ 3*(n+2)^s := by omega
  have h2 : 3 ≤ (n+2)^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    have := Nat.mul_le_mul (show 2≤n+2 by omega) (show 2≤n+2 by omega)
    omega
  have h3 : 3*(n+2)^s ≤ (n+2)^(s+2) := by
    rw [Nat.pow_add,Nat.mul_comm ((n+2)^s) ((n+2)^2)]
    exact Nat.mul_le_mul_right _ h2
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans h1 h3) c

-- If every known candidate with syntactically distinct padded input
-- fails, all members of the supplied padding fiber are bad at once.
theorem failed_fiber {F W : Type} (pad : F → W → F)
    (good : F → Prop) (f : F) (ws : List W)
    (h : ¬ ∃ w, w ∈ ws ∧ good (pad f w)) :
    ∀ w, w ∈ ws → ¬ good (pad f w) := by
  intro w hm hg; exact h ⟨w,hm,hg⟩

#print axioms block_length
#print axioms block_injective
#print axioms pads_length
#print axioms take_block
#print axioms drop_block
#print axioms pads_injective
#print axioms padded_length
#print axioms padded_injective
#print axioms satBlock_true
#print axioms all_pads_true
#print axioms pick_sound
#print axioms pick_complete
#print axioms no_pick_iff
#print axioms no_refuter_forces_length_escape
#print axioms no_robust_windows
#print axioms simulation_size_bound
#print axioms failed_fiber
end RefuterProfiles1135
