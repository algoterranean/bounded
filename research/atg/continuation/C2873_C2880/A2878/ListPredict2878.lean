import PaperII
namespace ATG.PaperII.ListPredict2878

def keep (i : Nat) (b : Bool) (L : List Word) : List Word :=
    L.filter (fun w => w[i]?.getD false == b)

theorem partition_count (i : Nat) (L : List Word) :
    (keep i false L).length+(keep i true L).length=L.length := by
  induction L with
  | nil => rfl
  | cons w ws ih =>
    unfold keep at *
    cases h : w[i]?.getD false <;> simp [h] at * <;> omega

theorem keep_mem (i : Nat) (w : Word) (L : List Word) (h : w∈L) :
    w∈keep i (w[i]?.getD false) L := by
  simp [keep,h]

def prediction (i : Nat) (L : List Word) : Bool :=
    (keep i true L).length ≥ (keep i false L).length

theorem wrong_halves (i : Nat) (L : List Word) (b : Bool)
    (h : prediction i L ≠ b) :
    2*(keep i b L).length≤L.length := by
  have hp := partition_count i L
  cases b with
  | false =>
    simp [prediction] at h
    omega
  | true =>
    simp [prediction] at h
    omega

theorem keep_length (i : Nat) (L : List Word) (b : Bool) :
    (keep i b L).length≤L.length := by
  unfold keep
  exact List.length_filter_le _ _

def run (truth : Word) : Nat → Nat → List Word → Nat × List Word
  | 0, _, L => (0,L)
  | t+1,i,L =>
    let b := truth[i]?.getD false
    let r := run truth t (i+1) (keep i b L)
    (r.1 + if prediction i L = b then 0 else 1,r.2)

theorem survives (truth : Word) (t i : Nat) (L : List Word) (h : truth∈L) :
    truth∈(run truth t i L).2 := by
  induction t generalizing i L with
  | zero => exact h
  | succ t ih =>
    unfold run
    exact ih (i+1) _ (keep_mem i truth L h)

theorem halving (truth : Word) (t i : Nat) (L : List Word) :
    2^(run truth t i L).1 * (run truth t i L).2.length ≤ L.length := by
  induction t generalizing i L with
  | zero => simp [run]
  | succ t ih =>
    let b := truth[i]?.getD false
    let K := keep i b L
    let r := run truth t (i+1) K
    have hr : 2^r.1*r.2.length≤K.length := ih (i+1) K
    change 2^(r.1 + if prediction i L = b then 0 else 1)*r.2.length≤L.length
    by_cases h : prediction i L=b
    · simp only [h,if_true,Nat.add_zero]
      exact Nat.le_trans hr (keep_length i L b)
    · simp only [h,if_false,Nat.pow_succ]
      have hh := wrong_halves i L b h
      calc
        2^r.1*2*r.2.length = 2*(2^r.1*r.2.length) := by ac_rfl
        _ ≤ 2*K.length := Nat.mul_le_mul_left 2 hr
        _ ≤ L.length := hh

theorem mistake_bound (truth : Word) (t i : Nat) (L : List Word) (h : truth∈L) :
    2^(run truth t i L).1≤L.length := by
  have hs := survives truth t i L h
  have hp : 1≤(run truth t i L).2.length := by
    have hp' := List.length_pos_of_mem hs
    omega
  calc
    2^(run truth t i L).1 = 2^(run truth t i L).1*1 := by simp
    _ ≤ 2^(run truth t i L).1*(run truth t i L).2.length := Nat.mul_le_mul_left _ hp
    _ ≤ L.length := halving truth t i L

#print axioms partition_count
#print axioms keep_mem
#print axioms wrong_halves
#print axioms keep_length
#print axioms survives
#print axioms halving
#print axioms mistake_bound
end ATG.PaperII.ListPredict2878
