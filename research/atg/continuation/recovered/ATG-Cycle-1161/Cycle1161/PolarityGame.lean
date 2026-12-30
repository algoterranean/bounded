import Std
set_option autoImplicit false
namespace Cycle1161

abbrev Pair := Nat × Nat
abbrev Batch := List Pair
abbrev Verifier := Nat → Nat → Bool

def chooseWitness (v : Verifier) (F : Nat) : Batch → Option Nat
  | [] => none
  | (G,w)::xs => if G == F && v F w then some w else chooseWitness v F xs

def mentioned (F : Nat) (xs : Batch) : Bool :=
  xs.any (fun p => p.1 == F)

def reply (v : Verifier) (F : Nat) : List Batch → Option Nat
  | [] => none
  | xs::rest => if mentioned F xs then chooseWitness v F xs else reply v F rest

def locallyCorrect (v : Verifier) (F w : Nat) (a : Option Nat) : Prop :=
  match a with
  | some b => v F b = true
  | none => v F w = false

theorem chooseWitness_sound (v : Verifier) (F a : Nat) (xs : Batch)
    (h : chooseWitness v F xs = some a) : v F a = true := by
  induction xs with
  | nil => simp [chooseWitness] at h
  | cons p ps ih =>
    rcases p with ⟨G,w⟩
    by_cases ht : G == F && v F w
    · simp [chooseWitness, ht] at h
      have hv : v F w = true := by
        cases h' : v F w
        · simp [h'] at ht
        · rfl
      simpa [h] using hv
    · simp [chooseWitness, ht] at h
      exact ih h

theorem chooseWitness_covers (v : Verifier) (F w : Nat) (xs : Batch)
    (hm : (F,w) ∈ xs) (hv : v F w = true) :
    ∃ a, chooseWitness v F xs = some a := by
  induction xs with
  | nil => simp at hm
  | cons p ps ih =>
    rcases p with ⟨G,u⟩
    simp only [List.mem_cons] at hm
    rcases hm with he | hm
    · cases he
      exact ⟨w, by simp [chooseWitness, hv]⟩
    · by_cases ht : G == F && v F u
      · exact ⟨u, by simp [chooseWitness, ht]⟩
      · obtain ⟨a,ha⟩ := ih hm
        exact ⟨a, by simpa [chooseWitness, ht] using ha⟩

theorem one_batch_correct (v : Verifier) (F w : Nat) (xs : Batch)
    (hm : (F,w) ∈ xs) : locallyCorrect v F w (chooseWitness v F xs) := by
  cases h : chooseWitness v F xs with
  | none =>
    simp [locallyCorrect]
    cases hv : v F w
    · rfl
    · obtain ⟨a,ha⟩ := chooseWitness_covers v F w xs hm hv
      rw [h] at ha
      contradiction
  | some a => exact chooseWitness_sound v F a xs h

theorem reply_yes_sound (v : Verifier) (F a : Nat) (batches : List Batch)
    (h : reply v F batches = some a) : v F a = true := by
  induction batches with
  | nil => simp [reply] at h
  | cons b bs ih =>
    by_cases ht : mentioned F b
    · simp [reply, ht] at h
      exact chooseWitness_sound v F a b h
    · simp [reply, ht] at h
      exact ih h

theorem reply_fresh (v : Verifier) (F : Nat) (old : List Batch) (new : Batch)
    (hf : ∀ b ∈ old, mentioned F b = false)
    (hn : mentioned F new = true) :
    reply v F (old ++ [new]) = chooseWitness v F new := by
  induction old with
  | nil => simp [reply, hn]
  | cons b bs ih =>
    have h1 := hf b (List.Mem.head _)
    have h2 : ∀ a ∈ bs, mentioned F a = false := by
      intro a ha
      exact hf a (List.Mem.tail _ ha)
    simp [reply,h1,ih h2]

theorem mentioned_of_mem (F w : Nat) (xs : Batch) (hm : (F,w) ∈ xs) :
    mentioned F xs = true := by
  unfold mentioned
  apply List.any_eq_true.mpr
  exact ⟨(F,w),hm,by simp⟩

theorem failure_is_reversal (v : Verifier) (F w : Nat) (old : List Batch) (new : Batch)
    (hm : (F,w) ∈ new)
    (hfail : ¬ locallyCorrect v F w (reply v F (old ++ [new]))) :
    v F w = true ∧ reply v F (old ++ [new]) = none ∧
      ∃ b ∈ old, mentioned F b = true := by
  cases h : reply v F (old ++ [new]) with
  | some a =>
    exact False.elim (hfail (by simpa [locallyCorrect,h] using reply_yes_sound v F a _ h))
  | none =>
    have hv : v F w = true := by
      cases ht : v F w
      · exact False.elim (hfail (by simp [locallyCorrect,h,ht]))
      · rfl
    refine ⟨hv,rfl,?_⟩
    classical
    by_cases hn : ∃ b ∈ old, mentioned F b = true
    · exact hn
    · have hf : ∀ b ∈ old, mentioned F b = false := by
        intro b hb
        cases ht : mentioned F b
        · rfl
        · exact False.elim (hn ⟨b,hb,ht⟩)
      have eq := reply_fresh v F old new hf (mentioned_of_mem F w new hm)
      have good := one_batch_correct v F w new hm
      exact False.elim (hfail (eq.symm ▸ good))

theorem no_fresh_failure (v : Verifier) (F w : Nat) (old : List Batch) (new : Batch)
    (hm : (F,w) ∈ new) (hf : ∀ b ∈ old, mentioned F b = false) :
    locallyCorrect v F w (reply v F (old ++ [new])) := by
  rw [reply_fresh v F old new hf (mentioned_of_mem F w new hm)]
  exact one_batch_correct v F w new hm


theorem union_covers_any_branch (v : Verifier) (F w : Nat)
    (selected allCandidates : Batch)
    (sub : ∀ p ∈ selected, p ∈ allCandidates)
    (hm : (F,w) ∈ selected) :
    locallyCorrect v F w (chooseWitness v F allCandidates) :=
  one_batch_correct v F w allCandidates (sub (F,w) hm)

-- A finite depth bound for uniform polynomial evaluator growth.
theorem depth_envelope (n b d : Nat) : (n^(b^d))^b = n^(b^(d+1)) := by
  rw [← Nat.pow_mul,Nat.pow_succ]

#print axioms chooseWitness_sound
#print axioms chooseWitness_covers
#print axioms one_batch_correct
#print axioms reply_yes_sound
#print axioms reply_fresh
#print axioms mentioned_of_mem
#print axioms failure_is_reversal
#print axioms no_fresh_failure
#print axioms union_covers_any_branch
#print axioms depth_envelope
end Cycle1161
