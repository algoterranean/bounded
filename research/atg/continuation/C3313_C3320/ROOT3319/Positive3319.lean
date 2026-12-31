import Std
namespace Root3319
/-- A diagonal numerical code / elapsed budget. No guarantee that the
    interpreter output is correct: validation is separate. -/
def stage (code elapsed : Nat) : Nat := max (code+1) (elapsed+1)
theorem stage_admits (code elapsed : Nat) :
    code < stage code elapsed ∧ elapsed < stage code elapsed := by
  unfold stage
  omega

/-- Numeric code cost is absorbed into a variable degree on any base≥2. -/
theorem max_paid (n m d code t : Nat)
    (hc : code+1 ≤ 2^m) (ht : t+1 ≤ (n+2)^d) :
    stage code t ≤ (n+2)^(m+d) := by
  have b : 2 ≤ n+2 := by omega
  have hp : 2^m ≤ (n+2)^m := Nat.pow_le_pow_left b _
  have hd : (n+2)^d ≤ (n+2)^(m+d) :=
    Nat.pow_le_pow_right (by omega : 0<n+2) (by omega)
  have hm : (n+2)^m ≤ (n+2)^(m+d) :=
    Nat.pow_le_pow_right (by omega : 0<n+2) (by omega)
  have hc' := Nat.le_trans hc (Nat.le_trans hp hm)
  have ht' := Nat.le_trans ht hd
  unfold stage
  omega

theorem poly_stage_absorb (n s q a : Nat) (hs : s ≤ (n+2)^q)
    (hq : 1 ≤ q) :
    (n+s+2)^a ≤ (n+2)^((q+1)*a) := by
  have hn : n+2 ≤ (n+2)^q := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<n+2) hq
  have hsum : n+s+2 ≤ 2*(n+2)^q := by omega
  have hbase : 2*(n+2)^q ≤ (n+2)^(q+1) := by
    rw [Nat.pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right ((n+2)^q) (by omega : 2≤n+2)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans hsum hbase) _

/-- A bounded-cost witness program would have been found before the
    claimed timeout. Does NOT require a physical timeout history as input. -/
theorem timeout_forces_cost (n s q a d elapsed : Nat)
    (hs : s ≤ (n+2)^q) (hq : 1 ≤ q)
    (hdeg : (q+1)*a ≤ d)
    (htime : elapsed ≤ (n+s+2)^a)
    (htimeout : (n+2)^d < elapsed) : False := by
  have h := poly_stage_absorb n s q a hs hq
  have hpow := Nat.pow_le_pow_right (by omega : 0<n+2) hdeg
  exact (Nat.not_lt_of_ge (Nat.le_trans htime (Nat.le_trans h hpow))) htimeout

/-- Every prefix extends a SAT witness when the chosen child is correctly
    signed. On arbitrary candidate machines, only the final Val is trusted. -/
theorem greedy_step {P : Type} (good : P → Prop) (z o : P → P)
    (split : ∀ p, good p ↔ good (z p) ∨ good (o p))
    (decide0 : P→Bool)
    (correct : ∀ p, decide0 p=true ↔ good (z p))
    (p : P) (hp : good p) :
    good (if decide0 p then z p else o p) := by
  cases h:decide0 p with
  | true => simpa [h] using (correct p).1 h
  | false =>
    have hn : ¬ good (z p) := by
      intro hy
      have h' := (correct p).2 hy
      rw [h] at h'; contradiction
    rcases (split p).1 hp with hz|ho
    · exact False.elim (hn hz)
    · simpa [h] using ho

def chain {P:Type} (step:P→P) (p:P) : Nat→P
| 0 => p
| n+1 => step (chain step p n)

theorem chain_preserves {P:Type} (good:P→Prop) (step:P→P)
    (pres:∀ p,good p→good (step p)) (p:P) (hp:good p) :
    ∀ n, good (chain step p n) := by
  intro n
  induction n with
  | zero => exact hp
  | succ n ih => exact pres _ ih

/-- A clocked verifier search on positive inputs is sufficient for a
    TWO-sided decision rule; no NP certificate for a negative answer. -/
theorem clocked_decision {F W:Type} (valid:F→W→Prop)
    (find:F→Option W)
    (sound:∀ f w,find f=some w→valid f w)
    (complete:∀ f, (∃ w,valid f w) → ∃ w,find f=some w) :
    ∀ f, (find f).isSome=true ↔ ∃ w,valid f w := by
  intro f
  constructor
  · intro h
    cases hf:find f with
    | none => simp [hf] at h
    | some w => exact ⟨w,sound f w hf⟩
  · intro h
    obtain ⟨w,hw⟩ := complete f h
    simp [hw]

/-- Interleaving exhausted negative certification with arbitrary candidate
    output cannot corrupt soundness if returned positives really validate. -/
def race {W:Type} (pos:Option W) (fallback:Option W) : Option W :=
  match pos with | some w => some w | none => fallback
theorem race_sound_complete {W:Type} (valid:W→Prop) (pos fallback:Option W)
    (ps:∀ w,pos=some w→valid w) (fs:∀ w,fallback=some w→valid w)
    (fc:(∃ w,valid w)→∃ w,fallback=some w) :
    (∀ w,race pos fallback=some w→valid w) ∧
      ((∃ w,valid w)→∃ w,race pos fallback=some w) := by
  cases hp:pos with
  | none =>
    change (∀ w, fallback=some w→valid w) ∧ ((∃ w,valid w)→∃ w,fallback=some w)
    exact ⟨fs,fc⟩
  | some w =>
    constructor
    · intro v hv
      simp [race] at hv
      subst v
      exact ps w hp
    · intro _
      exact ⟨w,by simp [race]⟩

#print axioms stage_admits
#print axioms max_paid
#print axioms poly_stage_absorb
#print axioms timeout_forces_cost
#print axioms greedy_step
#print axioms chain_preserves
#print axioms clocked_decision
#print axioms race_sound_complete
end Root3319
