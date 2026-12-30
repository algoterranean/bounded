import Std
namespace ATG.G2596
def clip (C x : Nat) := min C x
theorem clip_eq {C x : Nat} (h : x≤C) : clip C x=x := Nat.min_eq_right h
theorem clip_full {C x : Nat} (h : C≤x) : clip C x=C := Nat.min_eq_left h
theorem clip_lt {C x : Nat} (h : clip C x<C) : clip C x=x := by
  by_cases hc : x≤C
  · exact clip_eq hc
  · rw [clip_full (by omega)] at h
    omega
theorem clip_add (C a b : Nat) :
    clip C (a+b)=clip C (clip C a+clip C b) := by
  by_cases ha : a≤C <;> by_cases hb : b≤C
  · rw [clip_eq ha,clip_eq hb]
  · rw [clip_eq ha,clip_full (by omega : C≤b)]
    rw [clip_full (by omega : C≤a+b),clip_full (by omega : C≤a+C)]
  · rw [clip_full (by omega : C≤a),clip_eq hb]
    rw [clip_full (by omega : C≤a+b),clip_full (by omega : C≤C+b)]
  · rw [clip_full (by omega : C≤a),clip_full (by omega : C≤b)]
    rw [clip_full (by omega : C≤a+b),clip_full (by omega : C≤C+C)]
theorem clip_mul (C a b : Nat) :
    clip C (a*b)=clip C (clip C a*clip C b) := by
  by_cases hc : C=0
  · simp [hc,clip]
  by_cases ha0 : a=0
  · simp [ha0,clip]
  by_cases hb0 : b=0
  · simp [hb0,clip]
  have hC : 1≤C := by omega
  have hab : a≤a*b := by simpa using Nat.mul_le_mul_left a (show 1≤b by omega)
  have hba : b≤a*b := by simpa using Nat.mul_le_mul_right b (show 1≤a by omega)
  have hclipa : 1≤clip C a := Nat.le_min.mpr ⟨hC,by omega⟩
  have hclipb : 1≤clip C b := Nat.le_min.mpr ⟨hC,by omega⟩
  by_cases ha : a≤C
  · by_cases hb : b≤C
    · rw [clip_eq ha,clip_eq hb]
    · rw [clip_full (by omega : C≤a*b),clip_full (by omega : C≤b)]
      apply Eq.symm
      exact clip_full (by simpa using Nat.mul_le_mul_right C hclipa)
  · rw [clip_full (by omega : C≤a*b),clip_full (by omega : C≤a)]
    apply Eq.symm
    exact clip_full (by simpa using Nat.mul_le_mul_left C hclipb)
theorem pow_two_ge (n : Nat) : n≤2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have h : 1≤2^n := Nat.one_le_pow _ _ (by decide)
    omega
theorem clip_pow (C a b : Nat) (hC : 2≤C) :
    clip C (a^b)=clip C ((clip C a)^(clip C b)) := by
  by_cases hb0 : b=0
  · simp [hb0,clip]
  by_cases ha0 : a=0
  · have hb' : clip C b ≠ 0 := by
      have h : 1≤clip C b := Nat.le_min.mpr ⟨by omega,by omega⟩
      omega
    rw [ha0,show clip C 0=0 by simp [clip],Nat.zero_pow (show 0<b by omega),Nat.zero_pow (show 0<clip C b by omega)]
  by_cases ha1 : a=1
  · simp [ha1,clip_eq (show 1≤C by omega)]
  have ha2 : 2≤a := by omega
  by_cases hb : b≤C
  · rw [clip_eq hb]
    by_cases ha : a≤C
    · rw [clip_eq ha]
    · rw [clip_full (by omega : C≤a)]
      have hl : C≤a^b := Nat.le_trans (show C≤a by omega) (by simpa using Nat.pow_le_pow_right (show 0<a by omega) (show 1≤b by omega))
      have hr : C≤C^b := by simpa using Nat.pow_le_pow_right (show 0<C by omega) (show 1≤b by omega)
      rw [clip_full hl,clip_full hr]
  · rw [clip_full (by omega : C≤b)]
    have ha' : 2≤clip C a := Nat.le_min.mpr ⟨hC,ha2⟩
    have hl : C≤a^b := Nat.le_trans (pow_two_ge C) (Nat.le_trans (Nat.pow_le_pow_left ha2 C) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hr : C≤(clip C a)^C := Nat.le_trans (pow_two_ge C) (Nat.pow_le_pow_left ha' C)
    rw [clip_full hl,clip_full hr]
theorem clip_min (C a b : Nat) :
    clip C (min a b)=clip C (min (clip C a) (clip C b)) := by unfold clip; omega
theorem clip_max (C a b : Nat) :
    clip C (max a b)=clip C (max (clip C a) (clip C b)) := by
  unfold clip
  omega
inductive Expr where
  | constant : Nat → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | pow : Expr → Expr → Expr
  | mn : Expr → Expr → Expr
  | mx : Expr → Expr → Expr
def eval (e : Nat → Nat) : Expr → Nat
  | .constant n => n
  | .var n => e n
  | .add a b => eval e a+eval e b
  | .mul a b => eval e a*eval e b
  | .pow a b => eval e a^eval e b
  | .mn a b => min (eval e a) (eval e b)
  | .mx a b => max (eval e a) (eval e b)
def capped (C : Nat) (e : Nat → Nat) : Expr → Nat
  | .constant n => clip C n
  | .var n => clip C (e n)
  | .add a b => clip C (capped C e a+capped C e b)
  | .mul a b => clip C (capped C e a*capped C e b)
  | .pow a b => clip C (capped C e a^capped C e b)
  | .mn a b => clip C (min (capped C e a) (capped C e b))
  | .mx a b => clip C (max (capped C e a) (capped C e b))
theorem capped_exact (C : Nat) (hC : 2≤C) (e : Nat→Nat) (t : Expr) :
    capped C e t=clip C (eval e t) := by
  induction t with
  | constant | var => rfl
  | add a b ia ib => simp only [capped,eval,ia,ib,← clip_add]
  | mul a b ia ib => simp only [capped,eval,ia,ib,← clip_mul]
  | pow a b ia ib => simp only [capped,eval,ia,ib,← clip_pow C _ _ hC]
  | mn a b ia ib => simp only [capped,eval,ia,ib,← clip_min]
  | mx a b ia ib => simp only [capped,eval,ia,ib,← clip_max]
theorem capped_recover (C : Nat) (hC : 2≤C) (e : Nat→Nat) (t : Expr)
    (h : capped C e t<C) : capped C e t=eval e t := by
  rw [capped_exact C hC] at *
  exact clip_lt h
#print axioms clip_add
#print axioms clip_mul
#print axioms clip_pow
#print axioms capped_exact
#print axioms capped_recover
end ATG.G2596
namespace ATG.G2596
theorem clip_const_sub (C a k : Nat) :
    clip C (a-k)=clip C (clip (C+k) a-k) := by
  unfold clip
  omega
theorem clip_const_div (C a k : Nat) (hk : 0<k) :
    clip C (a/k)=clip (C*k) a / k := by
  by_cases h : a≤C*k
  · rw [clip_eq h]
    apply clip_eq
    exact (Nat.div_le_iff_le_mul hk).mpr (by omega)
  · rw [clip_full (by omega : C*k≤a),Nat.mul_div_cancel _ hk]
    apply clip_full
    exact (Nat.le_div_iff_mul_le hk).mpr (by omega)
theorem clip_zero_test (C x : Nat) (hC : 0<C) : clip C x=0 ↔ x=0 := by
  unfold clip
  omega
theorem clip_threshold (C x k : Nat) (hC : k<C) : clip C x≤k ↔ x≤k := by
  unfold clip
  omega
#print axioms clip_const_sub
#print axioms clip_const_div
#print axioms clip_zero_test
#print axioms clip_threshold
end ATG.G2596
