import Std
namespace Cycle1150

structure Candidate (F W : Type) where
  cap : Nat
  check : Bool
  out : F → W

variable {F W : Type}

def eligible (size : F → Nat) (f : F) (c : Candidate F W) : Bool :=
  c.check && decide (size f ≤ c.cap)

def first (size : F → Nat) (f : F) : List (Candidate F W) → Option (Candidate F W)
  | [] => none
  | c::cs => if eligible size f c then some c else first size f cs

theorem first_mem_eligible (size : F → Nat) (f : F) (cs : List (Candidate F W))
    (c : Candidate F W) (h : first size f cs = some c) :
    c ∈ cs ∧ eligible size f c = true := by
  induction cs with
  | nil => simp [first] at h
  | cons x xs ih =>
    by_cases he : eligible size f x = true
    · simp [first, he] at h
      subst c
      exact ⟨by simp, he⟩
    · have hr : first size f xs = some c := by simpa [first,he] using h
      obtain ⟨hm,ht⟩ := ih hr
      exact ⟨by simp [hm],ht⟩

theorem first_exists (size : F → Nat) (f : F) (cs : List (Candidate F W))
    (h : ∃ c ∈ cs, eligible size f c = true) :
    ∃ c, first size f cs = some c := by
  induction cs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : eligible size f x = true
    · exact ⟨x, by simp [first,hx]⟩
    · obtain ⟨c,hc,he⟩ := h
      rcases List.mem_cons.mp hc with hxc|hxc
      · subst c; contradiction
      · obtain ⟨y,hy⟩ := ih ⟨c,hxc,he⟩
        exact ⟨y, by simpa [first,hx] using hy⟩

theorem fixed_prefix_covers_window (size : F → Nat) (cs : List (Candidate F W))
    (b : Nat) (h : ∃ c ∈ cs, c.check = true ∧ b ≤ c.cap) :
    ∀ f, size f ≤ b → ∃ c, first size f cs = some c := by
  intro f hf
  obtain ⟨c,hc,hcert,hb⟩ := h
  apply first_exists
  exact ⟨c,hc,by simp [eligible,hcert,Nat.le_trans hf hb]⟩

def correct (size : F → Nat) (V : F → W → Prop) (c : Candidate F W) : Prop :=
  ∀ f, size f ≤ c.cap → (∃ w, V f w) → V f (c.out f)

theorem chosen_verdict_correct (size : F → Nat) (V : F → W → Prop)
    (f : F) (cs : List (Candidate F W))
    (soundCert : ∀ c ∈ cs, c.check = true → correct size V c)
    (c : Candidate F W) (h : first size f cs = some c) :
    V f (c.out f) ↔ ∃ w, V f w := by
  obtain ⟨hm,he⟩ := first_mem_eligible size f cs c h
  have hbounds : c.check = true ∧ size f ≤ c.cap := by
    simpa [eligible] using he
  constructor
  · intro hv; exact ⟨c.out f,hv⟩
  · exact soundCert c hm hbounds.1 f hbounds.2

theorem universal_window_decider (size : F → Nat) (V : F → W → Prop)
    (cs : List (Candidate F W)) (b : Nat)
    (soundCert : ∀ c ∈ cs, c.check = true → correct size V c)
    (h : ∃ c ∈ cs, c.check = true ∧ b ≤ c.cap) :
    ∀ f, size f ≤ b →
      ∃ c, first size f cs = some c ∧ (V f (c.out f) ↔ ∃ w, V f w) := by
  intro f hf
  obtain ⟨c,hc⟩ := fixed_prefix_covers_window size cs b h f hf
  exact ⟨c,hc,chosen_verdict_correct size V f cs soundCert c hc⟩

/-- An external finite list of represented generator outputs cannot
cover all standard code indices, even when some outputs are nonstandard. -/
def maxStd : List (Option Nat) → Nat
  | [] => 0
  | none :: xs => maxStd xs
  | some n :: xs => max n (maxStd xs)

theorem mem_le_maxStd (xs : List (Option Nat)) (n : Nat)
    (h : some n ∈ xs) : n ≤ maxStd xs := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    rcases List.mem_cons.mp h with he|hr
    · subst x; exact Nat.le_max_left n (maxStd rest)
    · cases x with
      | none => exact ih hr
      | some z => exact Nat.le_trans (ih hr) (Nat.le_max_right z (maxStd rest))

theorem finite_prefix_misses_standard (xs : List (Option Nat)) :
    ∃ n : Nat, some n ∉ xs := by
  refine ⟨maxStd xs+1,?_⟩
  intro h
  have hl := mem_le_maxStd xs _ h
  omega

#print axioms first_mem_eligible
#print axioms first_exists
#print axioms fixed_prefix_covers_window
#print axioms chosen_verdict_correct
#print axioms universal_window_decider
#print axioms mem_le_maxStd
#print axioms finite_prefix_misses_standard
end Cycle1150
