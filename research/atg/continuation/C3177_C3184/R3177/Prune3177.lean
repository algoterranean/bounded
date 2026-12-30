import Std
namespace Prune3177

/-- Option.none is the absorbing halted state. Count actual bounded
transition iterations, not unbounded halting. -/
def run {S : Type} (step : S → Option S) : Nat → Option S → Option S
  | 0, s => s
  | n+1, s => (run step n s).bind step

theorem run_add {S : Type} (step : S → Option S) (n m : Nat) (s : Option S) :
    run step (n+m) s = run step m (run step n s) := by
  induction m with
  | zero => simp [run]
  | succ m ih => simp [run,ih]

theorem run_none {S : Type} (step : S → Option S) (n : Nat) :
    run step n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,ih]

theorem after_halt {S : Type} (step : S → Option S) (s : S)
    {n d : Nat} (h : run step n (some s)=none) (hd : n≤d) :
    run step d (some s)=none := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hd
  rw [run_add,h,run_none]

theorem beyond_threshold {S : Type} (step : S → Option S) (s : S) (D : Nat) :
    (∃ d≥D, run step d (some s)=none) ↔
    ∃ n, run step n (some s)=none := by
  constructor
  · rintro ⟨d,_,hd⟩
    exact ⟨d,hd⟩
  · rintro ⟨n,hn⟩
    exact ⟨max n D,Nat.le_max_right _ _,after_halt step s hn (Nat.le_max_left _ _)⟩

/-- The exact first-failure latch induces one winning disjunct.
Old suffix indices are positive; zero is the activated prefix. -/
def selected {I : Type} (bad : I → Bool) (old : I → Nat) (x : I) : Nat :=
  if bad x then 0 else old x

def Retains {I : Type} (bad : I → Bool) (old : I → Nat) (keep : Nat → Prop) : Prop :=
  ∀ x, keep (selected bad old x)

theorem prefix_removable {I : Type} (bad : I → Bool) (old : I → Nat)
    (positive : ∀ x, 0<old x) :
    Retains bad old (fun i => i≠0) ↔ ∀ x, bad x=false := by
  constructor
  · intro h x
    cases hb : bad x with
    | false => rfl
    | true => have hx:=h x; simp [selected,hb] at hx
  · intro h x
    simpa [selected,h x] using Nat.ne_of_gt (positive x)

theorem prefix_redundancy_iff_nonhalt {I S : Type} (step : S → Option S)
    (s : S) (bad : I → Bool) (old : I → Nat)
    (positive : ∀ x, 0<old x)
    (bridge : (∃ x,bad x=true) ↔ ∃ n,run step n (some s)=none) :
    Retains bad old (fun i=>i≠0) ↔ ¬∃ n,run step n (some s)=none := by
  rw [prefix_removable bad old positive,←bridge]
  constructor
  · intro h ⟨x,hx⟩
    simp [h x] at hx
  · intro h x
    cases hb : bad x with
    | false => rfl
    | true => exact False.elim (h ⟨x,hb⟩)

/-- Complete characterization of winning retained subsets when every
old critical suffix position is preserved with inactive prefix. -/
theorem retained_subset_iff {I : Type} (r : Nat) (bad : I → Bool)
    (old : I → Nat) (keep : Nat → Prop)
    (bounds : ∀ x,0<old x ∧ old x≤r)
    (critical : ∀ i,0<i → i≤r → ∃ x,bad x=false ∧ old x=i) :
    Retains bad old keep ↔
      (∀ i,0<i → i≤r → keep i) ∧ ((∃ x,bad x=true) → keep 0) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi hr
      obtain ⟨x,hb,ho⟩:=critical i hi hr
      simpa [selected,hb,ho] using h x
    · intro ⟨x,hb⟩
      simpa [selected,hb] using h x
  · intro h x
    cases hb : bad x with
    | false => simpa [selected,hb] using h.1 (old x) (bounds x).1 (bounds x).2
    | true => simpa [selected,hb] using h.2 ⟨x,hb⟩

#print axioms run_add
#print axioms run_none
#print axioms after_halt
#print axioms beyond_threshold
#print axioms prefix_removable
#print axioms prefix_redundancy_iff_nonhalt
#print axioms retained_subset_iff
end Prune3177
