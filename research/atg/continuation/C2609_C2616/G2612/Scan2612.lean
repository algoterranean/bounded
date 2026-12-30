import Hierarchy2612
namespace ATG.G2612
def clip (L x : Nat) := min L x
theorem clip_E (L x : Nat) : clip L (E (clip L x))=clip L (E x) := by
  unfold clip
  by_cases h:x≤L
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega : L≤x)]
    have h1:=E_gt L
    have h2:=E_gt x
    rw [Nat.min_eq_left (by omega : L≤E L),Nat.min_eq_left (by omega : L≤E x)]
def report (L budget : Nat) (v : Trace) : Option Trace :=
  if v.2<budget then some (clip L v.1,v.2) else none
def scanRepeat (g : Nat→Nat→Option Trace) : Nat→Nat→Nat→Option Trace
  | 0,x,b => if b=0 then none else some (x,0)
  | n+1,x,b => do
    let a←g x b
    let c←scanRepeat g n a.1 (b-a.2)
    return (c.1,a.2+c.2)
theorem scanRepeat_exact (L : Nat) (f : Nat→Trace) (g : Nat→Nat→Option Trace)
    (hg:∀ x b, b≤L → g (clip L x) b=report L b (f x)) :
    ∀ n x b, b≤L → scanRepeat g n (clip L x) b=report L b (repeatTrace f n x) := by
  intro n
  induction n with
  | zero =>
    intro x b hb
    simp only [scanRepeat,repeatTrace,report]
    by_cases he:b=0 <;> simp [he]
  | succ n ih =>
    intro x b hb
    simp only [scanRepeat,repeatTrace]
    rw [hg x b hb]
    by_cases ha : (f x).2<b
    · simp only [report,if_pos ha]
      change (scanRepeat g n (clip L (f x).1) (b-(f x).2)).bind (fun c => some (c.1,(f x).2+c.2)) = _
      rw [ih (f x).1 (b-(f x).2) (by omega)]
      unfold report
      by_cases hh : (repeatTrace f n (f x).1).2 < b-(f x).2
      · have ht:(f x).2+(repeatTrace f n (f x).1).2<b := by omega
        simp [hh,ht]
      · have ht:¬(f x).2+(repeatTrace f n (f x).1).2<b := by omega
        simp [hh,ht]
    · have hh:¬(f x).2+(repeatTrace f n (f x).1).2<b := by omega
      simp [report,ha,hh]
def scan (L : Nat) : Nat→Nat→Nat→Option Trace
  | 0,x,b => if 1<b then some (clip L (E x),1) else none
  | k+1,x,b =>
    if x+2≥b then none else scanRepeat (scan L k) (x+2) x b
theorem scan_exact (L k x b : Nat) (hb:b≤L) :
    scan L k (clip L x) b=report L b (trace k x) := by
  induction k generalizing x b with
  | zero =>
    simp only [scan,trace,report]
    rw [clip_E]
  | succ k ih =>
    simp only [scan,trace]
    by_cases hc : clip L x+2≥b
    · rw [if_pos hc]
      have hx : x+2≥b := by
        have hh:clip L x≤x := Nat.min_le_right ..
        omega
      have hq:∀ y,1≤(trace k y).2 :=
        fun y=>Nat.le_trans (Nat.one_le_pow _ _ (by decide)) (trace_count_bound k y)
      have hl := repeat_count_bound (trace k) 1 hq (x+2) x
      unfold report
      simp only [Nat.mul_one] at hl
      have hz:¬(repeatTrace (trace k) (x+2) x).2<b:=by omega
      simp [hz]
    · rw [if_neg hc]
      have hh : x≤L := by
        by_cases hx:x≤L
        · exact hx
        · have hcl : clip L x=L := Nat.min_eq_left (by omega)
          omega
      have he : clip L x=x := Nat.min_eq_right hh
      have hs := scanRepeat_exact L (trace k) (scan L k) (fun x b hb=>ih x b hb) (x+2) x b hb
      simpa [he] using hs
theorem scan_none_iff (L k x b : Nat) (hb:b≤L) :
    scan L k (clip L x) b=none ↔ b≤(trace k x).2 := by
  rw [scan_exact L k x b hb]
  unfold report
  by_cases h:(trace k x).2<b <;> simp [h] <;> omega
theorem scan_some_exact (L k x b : Nat) (hb:b≤L) {v : Trace}
    (h:scan L k (clip L x) b=some v) :
    v.1=clip L (trace k x).1 ∧ v.2=(trace k x).2 ∧ v.2<b := by
  rw [scan_exact L k x b hb] at h
  unfold report at h
  split at h
  · have he : (clip L (trace k x).1,(trace k x).2)=v := Option.some.inj h
    subst v
    exact ⟨rfl,rfl,by assumption⟩
  · contradiction
#print axioms scanRepeat_exact
#print axioms scan_exact
#print axioms scan_none_iff
#print axioms scan_some_exact
end ATG.G2612
