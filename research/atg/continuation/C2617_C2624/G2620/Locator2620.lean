import Std
namespace ATG.G2620
/-- Boolean adjacent transition finder; no monotonicity hypothesis. -/
def bisect (A : Nat→Bool) (lo hi : Nat) : Nat :=
  if h : lo+1<hi then
    let mid := (lo+hi)/2
    if A mid then bisect A mid hi else bisect A lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega
#check bisect.induct
theorem bisect_range (A : Nat→Bool) (lo hi : Nat) (h : lo<hi) :
    lo≤bisect A lo hi ∧ bisect A lo hi<hi := by
  fun_induction bisect A lo hi
  all_goals omega
theorem bisect_transition (A : Nat→Bool) (lo hi : Nat)
    (h : lo<hi) (ht : A lo=true) (hf : A hi=false) :
    A (bisect A lo hi)=true ∧ A (bisect A lo hi+1)=false := by
  fun_induction bisect A lo hi
  · rename_i lo hi h mid hA ih
    exact ih (by omega) (by simpa using hA) hf
  · rename_i lo hi h mid hA ih
    exact ih (by omega) ht (by simpa using hA)
  · rename_i lo hi h
    have he : hi=lo+1 := by omega
    rw [←he]; exact ⟨ht,hf⟩
#print axioms bisect_range
#print axioms bisect_transition
end ATG.G2620
namespace ATG.G2620
def prev (j : Nat) := if j=0 then 0 else 2^(j-1)
theorem prev_next (j : Nat) : prev (j+1)=2^j := by simp [prev]
theorem prev_lt (j : Nat) : prev j<2^j := by
  cases j with
  | zero => decide
  | succ j =>
    rw [prev_next,Nat.pow_succ]
    have h:=Nat.two_pow_pos j
    omega
def scan (A : Nat→Bool) (n j : Nat) : Nat :=
  let lo:=prev j
  let hi:=min n (2^j)
  if hn:n≤lo then n else
  if A hi=false then bisect A lo hi else
  if h:n≤2^j then n else scan A n (j+1)
termination_by n-prev j
decreasing_by
  rw [prev_next]
  have hp:=prev_lt j
  omega
#check scan.induct
theorem scan_range (A : Nat→Bool) (n j : Nat) :
    min n (prev j)≤scan A n j ∧ scan A n j≤n := by
  fun_induction scan A n j
  · omega
  · rename_i j lo hi hn ha
    have hp:=prev_lt j
    have hr:=bisect_range A lo hi (by dsimp [lo,hi];omega)
    dsimp [lo,hi] at *
    omega
  · omega
  · rename_i j lo hi hn ha hh ih
    rw [prev_next] at ih
    have hp:=prev_lt j
    omega
theorem scan_transition (A : Nat→Bool) (n j : Nat)
    (hn:prev j<n) (ht:A (prev j)=true) (hf:A n=false) :
    A (scan A n j)=true ∧ A (scan A n j+1)=false := by
  fun_induction scan A n j
  · omega
  · rename_i j lo hi hn' ha
    have hp:=prev_lt j
    exact bisect_transition A lo hi (by dsimp [lo,hi];omega) ht ha
  · rename_i j lo hi hn' ha hh
    have he : hi=n:=Nat.min_eq_left hh
    rw [he,hf] at ha
    contradiction
  · rename_i j lo hi hn' ha hh ih
    rw [prev_next] at ih
    have he : hi=2^j:=Nat.min_eq_right (by omega)
    exact ih (by omega) (by simpa [he] using ha)
def locate (A : Nat→Bool) (n : Nat) : Nat :=
  if A 0 then scan A n 0 else 0
theorem locate_transition (A : Nat→Bool) (n : Nat) (ht:A 0=true) (hf:A n=false) :
    locate A n<n ∧ A (locate A n)=true ∧ A (locate A n+1)=false := by
  have hn:0<n:=by
    by_cases h:n=0
    · rw [h,ht] at hf;contradiction
    · omega
  simp only [locate,ht,if_true]
  have hh:=scan_transition A n 0 (by simpa [prev] using hn) ht hf
  have hr:=scan_range A n 0
  refine ⟨?_,hh⟩
  by_cases h : scan A n 0=n
  · rw [h,hf] at hh; exact False.elim (Bool.noConfusion hh.1)
  · omega
#print axioms scan_range
#print axioms scan_transition
#print axioms locate_transition
end ATG.G2620
namespace ATG.G2620
theorem scan_clip_pow (A : Nat→Bool) (C n j d : Nat)
    (hn:2^(j+d)≤n) (hc:C≤2^(j+d)) :
    min C (scan A n j)=min C (scan A (2^(j+d)) j) := by
  induction d generalizing j with
  | zero =>
    simp only [Nat.add_zero] at hn hc ⊢
    have hp:=prev_lt j
    rw [scan.eq_def A n j,scan.eq_def A (2^j) j]
    simp only [Nat.min_eq_right hn,Nat.min_self,dif_neg (show ¬n≤prev j by omega),
      dif_neg (show ¬2^j≤prev j by omega)]
    by_cases h:A (2^j)=false
    · simp [h]
    · simp only [if_neg h,dif_pos (Nat.le_refl (2^j))]
      by_cases hq:n≤2^j
      · have he:n=2^j:=by omega
        simp [hq,he]
      · rw [dif_neg hq]
        have hr:=scan_range A n (j+1)
        rw [prev_next,Nat.min_eq_right hn] at hr
        rw [Nat.min_eq_left (show C≤scan A n (j+1) by omega),Nat.min_eq_left hc]
  | succ d ih =>
    have he: j+(d+1)=j+1+d:=by omega
    have hpow : 2^j<2^(j+(d+1)) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpn : 2^j≤n := by omega
    have hp:=prev_lt j
    rw [scan.eq_def A n j,scan.eq_def A (2^(j+(d+1))) j]
    simp only [Nat.min_eq_right hpn,Nat.min_eq_right (Nat.le_of_lt hpow),
      dif_neg (show ¬n≤prev j by omega),dif_neg (show ¬2^(j+(d+1))≤prev j by omega)]
    by_cases h:A (2^j)=false
    · simp [h]
    · simp only [if_neg h,dif_neg (show ¬n≤2^j by omega),dif_neg (show ¬2^(j+(d+1))≤2^j by omega)]
      rw [he]
      exact ih (j+1) (by simpa [he] using hn) (by simpa [he] using hc)
theorem locate_clip (A : Nat→Bool) (C n k : Nat) (hc:C≤2^k) :
    min C (locate A n)=min C (locate A (min n (2^k))) := by
  by_cases hn : n≤2^k
  · rw [Nat.min_eq_left hn]
  · rw [Nat.min_eq_right (by omega : 2^k≤n)]
    unfold locate
    split
    · simpa using scan_clip_pow A C n 0 k (by simpa using (show 2^k≤n by omega)) (by simpa using hc)
    · rfl
#print axioms scan_clip_pow
#print axioms locate_clip
end ATG.G2620
namespace ATG.G2620
theorem first_false_power_aux (A : Nat→Bool) (n j d : Nat)
    (hn:2^(j+d)≤n) (hf:A (2^(j+d))=false)
    (hp:∀ i<j+d,A (2^i)=true) :
    scan A n j=bisect A (prev (j+d)) (2^(j+d)) := by
  induction d generalizing j with
  | zero =>
    simp only [Nat.add_zero] at hn hf hp ⊢
    rw [scan.eq_def A n j]
    have hlt := prev_lt j
    simp [Nat.min_eq_right hn,dif_neg (show ¬n≤prev j by omega),hf]
  | succ d ih =>
    have he : j+(d+1)=j+1+d := by omega
    have hpow : 2^j<2^(j+(d+1)):=Nat.pow_lt_pow_right (by decide) (by omega)
    have hpw:=prev_lt j
    have hA:=hp j (by omega)
    rw [scan.eq_def A n j]
    simp only [Nat.min_eq_right (show 2^j≤n by omega),
      dif_neg (show ¬n≤prev j by omega),hA,Bool.true_eq_false,if_false,
      dif_neg (show ¬n≤2^j by omega)]
    rw [he]
    exact ih (j+1) (by simpa [he] using hn) (by simpa [he] using hf)
      (fun i hi=>hp i (by omega))
theorem locate_first_false_power (A : Nat→Bool) (n h : Nat)
    (ht:A 0=true) (hn:2^h≤n) (hf:A (2^h)=false)
    (hp:∀ j<h,A (2^j)=true)
    (inside:∀ i,prev h≤i → i<2^h → A i=true) :
    locate A n=2^h-1 := by
  unfold locate
  rw [if_pos ht]
  have hh:=first_false_power_aux A n 0 h (by simpa using hn) (by simpa using hf)
    (fun i hi=>hp i (by simpa using hi))
  simp only [Nat.zero_add] at hh
  rw [hh]
  have hprev:=prev_lt h
  have hr:=bisect_range A (prev h) (2^h) hprev
  have ht' := inside (prev h) (Nat.le_refl _) hprev
  have hb := bisect_transition A (prev h) (2^h) hprev ht' hf
  by_cases he:bisect A (prev h) (2^h)+1<2^h
  · have hcontr:=inside (bisect A (prev h) (2^h)+1) (by omega) he
    rw [hcontr] at hb
    exact False.elim (Bool.noConfusion hb.2.symm)
  · omega
#print axioms first_false_power_aux
#print axioms locate_first_false_power
end ATG.G2620
