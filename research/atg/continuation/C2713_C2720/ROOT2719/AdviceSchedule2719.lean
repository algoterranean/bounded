import Std
namespace AdviceSchedule2719

/-- Delimit each descriptor by unary bit length, then its actual bits.
No global count header is changed by suffix extension. -/
def frame (w : List Bool) : List Bool := List.replicate w.length true ++ [false] ++ w

def packedPrefix (s : Nat → List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => packedPrefix s n ++ frame (s n)

theorem packed_step (s : Nat → List Bool) (n : Nat) :
    packedPrefix s (n+1) = packedPrefix s n ++ frame (s n) := rfl

theorem frame_len (w : List Bool) : (frame w).length = 2*w.length+1 := by
  simp [frame]; omega

theorem pack_length_mono (s : Nat → List Bool) {i k : Nat} (h : i ≤ k) :
    (packedPrefix s i).length ≤ (packedPrefix s k).length := by
  induction k with
  | zero =>
    have he : i = 0 := by omega
    exact he ▸ Nat.le_refl _
  | succ k ih =>
    by_cases hk : i ≤ k
    · have h0 := ih hk
      simp [packedPrefix]; omega
    · have he : i = k+1 := by omega
      exact he ▸ Nat.le_refl _

theorem pack_contains (s : Nat → List Bool) {i k : Nat} (h : i ≤ k) :
    ∃ tail, packedPrefix s k = packedPrefix s i ++ tail := by
  induction k with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact ⟨[],by simp⟩
  | succ k ih =>
    by_cases hk : i ≤ k
    · obtain ⟨tail,ht⟩ := ih hk
      exact ⟨tail ++ frame (s k),by simp [packedPrefix,ht,List.append_assoc]⟩
    · have he : i = k+1 := by omega
      subst i
      exact ⟨[],by simp⟩

/-- No effective evaluation of the infinite descriptor sequence is required.
Each finite prefix has a finite threshold under an unbounded bit cap. -/
theorem finite_prefix_fits (s : Nat → List Bool) (i : Nat) :
    ∃ B, ∀ b ≥ B, ∃ k ≥ i, k ≤ b ∧ (packedPrefix s k).length ≤ b :=
  ⟨max i (packedPrefix s i).length, fun b hb =>
    ⟨i,Nat.le_refl _,by omega,by omega⟩⟩

theorem maximal_fit_grows (s : Nat → List Bool) (chosen : Nat → Nat)
    (maximal : ∀ b k, k ≤ b → (packedPrefix s k).length ≤ b → k ≤ chosen b) :
    ∀ i, ∃ B, ∀ b ≥ B, ∃ tail, packedPrefix s (chosen b) = packedPrefix s i ++ tail := by
  intro i
  refine ⟨max i (packedPrefix s i).length,?_⟩
  intro b hb
  exact pack_contains s (maximal b i (by omega) (by omega))

/-- Actual big-endian binary value with a leading marker. -/
def bitsVal : List Bool → Nat
  | [] => 0
  | h::t => (if h then 2^t.length else 0)+bitsVal t

theorem bitsVal_lt (w : List Bool) : bitsVal w < 2^w.length := by
  induction w with
  | nil => decide
  | cons h t ih =>
    cases h <;> simp [bitsVal,Nat.pow_succ] <;> omega

theorem marked_value_bound (w : List Bool) (m : Nat)
    (h : 2^w.length ≤ m+2) : bitsVal (true::w) < 2*(m+2) := by
  have ht := bitsVal_lt w
  simp [bitsVal]
  omega

/-- The controller sees the first successful selected entry, not an untrusted
suffix. This does not assume all suffix entries are safe. -/
def firstHit (s : List Nat) (f : Nat → Option Bool) : Option Bool :=
  match s with
  | [] => none
  | i::rest => match f i with
    | some v => some v
    | none => firstHit rest f

theorem firstHit_append_hit (s t : List Nat) (f : Nat → Option Bool)
    (v : Bool) (h : firstHit s f = some v) :
    firstHit (s++t) f = some v := by
  induction s with
  | nil => simp [firstHit] at h
  | cons i s ih =>
    simp [firstHit] at h ⊢
    cases hi : f i with
    | none =>
      simp [hi] at h ⊢
      exact ih h
    | some b =>
      simp [hi] at h ⊢
      exact h

theorem firstHit_origin (s : List Nat) (f : Nat → Option Bool) (v : Bool)
    (h : firstHit s f = some v) :
    ∃ i ∈ s, f i = some v := by
  induction s with
  | nil => simp [firstHit] at h
  | cons i s ih =>
    simp [firstHit] at h
    cases hi : f i with
    | none =>
      simp [hi] at h
      obtain ⟨j,hj,hv⟩ := ih h
      exact ⟨j, by simp [hj],hv⟩
    | some b =>
      simp [hi] at h
      exact ⟨i,by simp,by simpa [h] using hi⟩

/-- All prefix candidates locally truthful for a represented challenge
implies the first hit is truthful; no global-safe library is assumed. -/
theorem local_firstHit_truth (s : List Nat) (f : Nat → Option Bool)
    (v : Bool) (P : Bool)
    (coh : ∀ i ∈ s, ∀ b, f i = some b → b = P)
    (h : firstHit s f = some v) : v = P := by
  obtain ⟨i,hi,hv⟩ := firstHit_origin s f v h
  exact coh i hi v hv

#print axioms packed_step
#print axioms frame_len
#print axioms pack_length_mono
#print axioms pack_contains
#print axioms finite_prefix_fits
#print axioms maximal_fit_grows
#print axioms bitsVal_lt
#print axioms marked_value_bound
#print axioms firstHit_append_hit
#print axioms firstHit_origin
#print axioms local_firstHit_truth
end AdviceSchedule2719
