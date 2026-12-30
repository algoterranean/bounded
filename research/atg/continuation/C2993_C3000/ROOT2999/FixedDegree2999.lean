import Std
namespace FixedDegree2999

-- Literal old native five-tape trace length (rank header, full rows, terminal marker).
def traceSize (q width n t : Nat) :=
  (q+2)*width + (t+1)*(q+2+(n+2)+15*(t+1))+1

def clockSize (d t : Nat) := (d+1)*(t+1)+1

theorem physical_bound (q width n t d B : Nat)
    (hq : q+2 ≤ B) (hw : width ≤ B) (hn : n+2 ≤ B)
    (ht : t ≤ B) (hd : d+1 ≤ B) (hB : 1 ≤ B) :
    traceSize q width n t + clockSize d t ≤ 70 * B * B := by
  have htime : t+1 ≤ 2*B := by omega
  have hrank : (q+2)*width ≤ B*B := Nat.mul_le_mul hq hw
  have hrow : q+2+(n+2)+15*(t+1) ≤ 32*B := by omega
  have hhist := Nat.mul_le_mul htime hrow
  have hclock := Nat.mul_le_mul hd htime
  have hB2 : 1 ≤ B*B := by
    exact Nat.le_trans (by decide : 1 ≤ 1*1) (Nat.mul_le_mul hB hB)
  have hh' : (2*B)*(32*B) = 64*(B*B) := by
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have hc' : B*(2*B)=2*(B*B) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [hh'] at hhist
  rw [hc'] at hclock
  unfold traceSize clockSize
  rw [Nat.mul_assoc]
  omega

theorem fixed_cap_size (N q width n t d : Nat)
    (hq : q+2 ≤ N+2) (hw : width ≤ N+2) (hn : n+2 ≤ N+2)
    (hdN : d+1 ≤ N+2) (hd : 1 ≤ d)
    (ht : t ≤ (n+2)^d) :
    traceSize q width n t + clockSize d t ≤ 70*((N+2)^(2*d)) := by
  let B:=(N+2)^d
  have hb : N+2 ≤ B := by
    simpa [B] using Nat.pow_le_pow_right (by omega : 0<N+2) hd
  have hv : t≤B := Nat.le_trans ht (Nat.pow_le_pow_left hn d)
  have h := physical_bound q width n t d B
    (Nat.le_trans hq hb) (Nat.le_trans hw hb) (Nat.le_trans hn hb) hv
    (Nat.le_trans hdN hb) (by omega)
  rw [Nat.mul_assoc] at h
  have he : B*B=(N+2)^(2*d) := by
    unfold B
    rw [←Nat.pow_add]
    congr 1
    omega
  simpa only [he] using h

-- Abstract exact sign check on a single deterministic run:
-- YES needs a separate valid witness; NO needs invalidity of the supplied challenge.
def pass {W : Type} (V : W → Prop) (s : Option Bool) (w : W) : Prop :=
  match s with
  | none => False
  | some true => ∃ a, V a
  | some false => ¬V w

theorem always_yes_reduction {W : Type} (V : W → Prop) (w : W) :
    pass V (some true) w ↔ ∃ a, V a := Iff.rfl

theorem genuine_w_sign_only {W : Type} (V : W → Prop) (s : Option Bool)
    (w : W) (hw : V w) : pass V s w ↔ s=some true := by
  cases s with
  | none => simp [pass]
  | some b =>
    cases b
    · simp [pass,hw]
    · simp [pass]; exact ⟨w,hw⟩

theorem always_false_refuter {W : Type} (V : W → Prop) (w : W) :
    ¬ pass V (some true) w ↔ ∀ a, ¬ V a := by
  simp [pass]

#print axioms physical_bound
#print axioms fixed_cap_size
#print axioms always_yes_reduction
#print axioms genuine_w_sign_only
#print axioms always_false_refuter
end FixedDegree2999
