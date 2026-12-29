import Sharp

namespace G2420
open Hull

structure ArithOps (H : Hull) extends PackOps H where
  add : ∀ {x y}, H.rep x → H.rep y → H.rep (fun m=>x m+y m)
  mul : ∀ {x y}, H.rep x → H.rep y → H.rep (fun m=>x m*y m)
  sub : ∀ {x y}, H.rep x → H.rep y → H.rep (fun m=>x m-y m)
  div : ∀ {x y}, H.rep x → H.rep y → H.rep (fun m=>x m/y m)
  mod : ∀ {x y}, H.rep x → H.rep y → H.rep (fun m=>x m%y m)
  powLen : ∀ {x t}, H.rep x → H.rep t → H.rep (fun m=>x m ^ bits (t m))

namespace Term
def const (c:Nat) : Term H n := ⟨fun _=>c,fun _=>H.const c⟩
def addOne (a:Term H n) : Term H n := ⟨fun x=>a.run x+1,fun x=>H.succ (a.closed x)⟩
def sum (o:ArithOps H) (a b:Term H n) : Term H n := ⟨fun x=>a.run x+b.run x,fun x=>o.add (a.closed x) (b.closed x)⟩
def prod (o:ArithOps H) (a b:Term H n) : Term H n := ⟨fun x=>a.run x*b.run x,fun x=>o.mul (a.closed x) (b.closed x)⟩
def powLen (o:ArithOps H) (a b:Term H n) : Term H n := ⟨fun x=>a.run x ^ bits (b.run x),fun x=>o.powLen (a.closed x) (b.closed x)⟩
end Term

/-- Explicit strict normal form. Its verifier is a finite standard
Boolean test. Its single witness bound is numerical and exclusive. -/
structure Normal (H : Hull) (n : Nat) where
  bound : Term H n
  check : Args n → Nat → Bool

def Normal.holds (N : Normal H n) (x : Env H n) : Prop :=
  ∃ w : H.Value, H.U.mem (fun m=>w.val m<N.bound.run (Env.at x m) ∧ N.check (Env.at x m) (w.val m)=true)

def Normal.ofSharp (p : Sharp H n) : Normal H n :=
  ⟨Term.const 1,fun x _=>p.check x⟩

theorem Normal.ofSharp_correct (p : Sharp H n) (x : Env H n) :
    (Normal.ofSharp p).holds x ↔ p.holds x := by
  rw [p.coord]
  constructor
  · rintro ⟨w,hw⟩
    exact H.U.mono (fun m h=>(p.check_correct _).mp h.2) hw
  · intro hp
    exact ⟨H.zero,H.U.mono (fun m h=>⟨Nat.zero_lt_one,(p.check_correct _).mpr h⟩) hp⟩

/-- Encode pair (a,b) by a + radix*b. -/
def pair (radix a b : Nat) : Nat := a + radix*b

theorem pair_bound (r s a b : Nat) (ha:a<r) (hb:b<s) : pair r a b < r*s := by
  unfold pair
  calc
    a+r*b < r+r*b := Nat.add_lt_add_right ha _
    _ = r*(b+1) := by rw [Nat.mul_add]; simp [Nat.add_comm]
    _ ≤ r*s := Nat.mul_le_mul_left _ (by omega)

theorem pair_low (r a b : Nat) (ha:a<r) : pair r a b % r = a := by simp [pair,Nat.mod_eq_of_lt ha]
theorem pair_high (r a b : Nat) (ha:a<r) : pair r a b / r = b := by
  unfold pair
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ha,Nat.zero_add]

def Normal.andN (o : ArithOps H) (A B : Normal H n) : Normal H n :=
  ⟨Term.prod o A.bound B.bound,fun x w =>
    let r := A.bound.run x
    decide (w%r<r) && A.check x (w%r) && decide (w/r < B.bound.run x) && B.check x (w/r)⟩

theorem Normal.and_correct (o : ArithOps H) (A B : Normal H n) (x : Env H n) :
    (Normal.andN o A B).holds x ↔ A.holds x ∧ B.holds x := by
  constructor
  · rintro ⟨w,hw⟩
    let a : H.Value := ⟨fun m=>w.val m % A.bound.run (Env.at x m),
      o.mod w.property (A.bound.closed x)⟩
    let b : H.Value := ⟨fun m=>w.val m / A.bound.run (Env.at x m),
      o.div w.property (A.bound.closed x)⟩
    have hA : H.U.mem (fun m=>a.val m<A.bound.run (Env.at x m) ∧ A.check (Env.at x m) (a.val m)=true) := by
      apply H.U.mono _ hw
      intro m h
      simp only [Normal.andN,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨h.2.1.1.1,h.2.1.1.2⟩
    have hB : H.U.mem (fun m=>b.val m<B.bound.run (Env.at x m) ∧ B.check (Env.at x m) (b.val m)=true) := by
      apply H.U.mono _ hw
      intro m h
      simp only [Normal.andN,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨h.2.1.2,h.2.2⟩
    exact ⟨⟨a,hA⟩,⟨b,hB⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let w : H.Value := ⟨fun m=>pair (A.bound.run (Env.at x m)) (a.val m) (b.val m),
      o.add a.property (o.mul (A.bound.closed x) b.property)⟩
    refine ⟨w,H.U.mono (fun m h=>?_) (H.U.inter ha hb)⟩
    dsimp [Normal.andN,Term.prod,w]
    refine ⟨pair_bound _ _ _ _ h.1.1 h.2.1,?_⟩
    rw [pair_low _ _ _ h.1.1,pair_high _ _ _ h.1.1]
    simp [h.1.1,h.1.2,h.2.1,h.2.2]

def Normal.orN (o : ArithOps H) (A B : Normal H n) : Normal H n :=
  ⟨Term.sum o A.bound B.bound,fun x w=>
    if w<A.bound.run x then A.check x w else B.check x (w-A.bound.run x)⟩

theorem Normal.or_correct (o : ArithOps H) (A B : Normal H n) (x : Env H n) :
    (Normal.orN o A B).holds x ↔ A.holds x ∨ B.holds x := by
  constructor
  · rintro ⟨w,hw⟩
    rcases H.U.split (fun m => w.val m < A.bound.run (Env.at x m)) with ha|hb
    · refine Or.inl ⟨w,H.U.mono (fun m h=>?_) (H.U.inter hw ha)⟩
      exact ⟨h.2,by simpa [Normal.orN,h.2] using h.1.2⟩
    · let b : H.Value := ⟨fun m=>w.val m-A.bound.run (Env.at x m),
        o.sub w.property (A.bound.closed x)⟩
      refine Or.inr ⟨b,H.U.mono (fun m h=>?_) (H.U.inter hw hb)⟩
      have hh : w.val m < A.bound.run (Env.at x m) + B.bound.run (Env.at x m) := h.1.1
      exact ⟨by dsimp [b];omega,by simpa [Normal.orN,h.2,b] using h.1.2⟩
  · rintro (⟨a,ha⟩|⟨b,hb⟩)
    · refine ⟨a,H.U.mono (fun m h=>?_) ha⟩
      exact ⟨by change a.val m < A.bound.run (Env.at x m) + B.bound.run (Env.at x m); omega,
        by simpa [Normal.orN,h.1] using h.2⟩
    · let w : H.Value := ⟨fun m=>A.bound.run (Env.at x m)+b.val m,o.add (A.bound.closed x) b.property⟩
      refine ⟨w,H.U.mono (fun m h=>?_) hb⟩
      dsimp [w,Normal.orN,Term.sum]
      constructor
      · omega
      · rw [if_neg (by omega)]
        simpa using h.2

/-- The outer quantifier bound t pays the low radix t+1; the externally
computed common polynomial-length majorant B covers every inner witness
bound on the allowed interval. The actual child witness bound is checked. -/
def Normal.existsN (o : ArithOps H) (t M : Term H n) (A : Normal H (n+1)) : Normal H n :=
  ⟨Term.prod o (Term.addOne t) M,fun x z=>
    let r:=t.run x+1
    let y:=z%r
    let w:=z/r
    decide (y≤t.run x) && decide (w<A.bound.run (push y x)) && A.check (push y x) w⟩

theorem Normal.exists_correct (o : ArithOps H) (t M : Term H n) (A : Normal H (n+1))
    (major : ∀ x y, y≤t.run x → A.bound.run (push y x)≤M.run x) (x : Env H n) :
    (Normal.existsN o t M A).holds x ↔
      ∃ y : H.Value, H.U.mem (fun m=>y.val m≤t.run (Env.at x m)) ∧ A.holds (push y x) := by
  constructor
  · rintro ⟨z,hz⟩
    let y : H.Value := ⟨fun m=>z.val m%(t.run (Env.at x m)+1),o.mod z.property (H.succ (t.closed x))⟩
    let w : H.Value := ⟨fun m=>z.val m/(t.run (Env.at x m)+1),o.div z.property (H.succ (t.closed x))⟩
    refine ⟨y,H.U.mono (fun m h=>?_ ) hz,⟨w,H.U.mono (fun m h=>?_ ) hz⟩⟩
    · simp only [Normal.existsN,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.2.1.1
    · simp only [Normal.existsN,Bool.and_eq_true,decide_eq_true_eq] at h
      simpa only [push_at] using And.intro h.2.1.2 h.2.2
  · rintro ⟨y,hy,⟨w,hw⟩⟩
    let z : H.Value := ⟨fun m=>pair (t.run (Env.at x m)+1) (y.val m) (w.val m),
      o.add y.property (o.mul (H.succ (t.closed x)) w.property)⟩
    refine ⟨z,H.U.mono (fun m h=>?_) (H.U.inter hy hw)⟩
    rw [push_at] at h
    have hle : y.val m<t.run (Env.at x m)+1 := by omega
    have hW : w.val m<M.run (Env.at x m) :=
      Nat.lt_of_lt_of_le h.2.1 (major _ _ h.1)
    dsimp [Normal.existsN,Term.prod,Term.addOne,z]
    refine ⟨pair_bound _ _ _ _ hle hW,?_⟩
    rw [pair_low _ _ _ hle,pair_high _ _ _ hle]
    simp [h.1,h.2.1,h.2.2]

/-- Sharp universal with an exclusive binary-length bound. Every certificate
slot carries the actual child bound and predicate. Inclusive bounds can
use the ordinary paid word 2*t+1, with length bits(t)+1. -/
def Normal.allN (o : ArithOps H) (t M : Term H n) (A : Normal H (n+1)) : Normal H n :=
  ⟨Term.powLen o M t,fun x z =>
    (List.range (bits (t.run x))).all (fun i=>
      let w:=digit (M.run x) z i
      decide (w < A.bound.run (push i x)) && A.check (push i x) w)⟩

theorem Normal.all_check (o : ArithOps H) (t M : Term H n) (A : Normal H (n+1))
    (x : Args n) (z : Nat) :
    (z < (Normal.allN o t M A).bound.run x ∧ (Normal.allN o t M A).check x z=true) ↔
    PackCheck (M.run x) (bits (t.run x)) z
      (fun i w=>w < A.bound.run (push i x) ∧ A.check (push i x) w=true) := by
  simp only [Normal.allN,Term.powLen,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,PackCheck]

theorem Normal.all_correct {D : Solver H} (o : ArithOps H) (t M : Term H n) (A : Normal H (n+1))
    (major : ∀ x y, y<bits (t.run x) → A.bound.run (push y x)≤M.run x)
    (positive : ∀ x,M.run x>0) (x : Env H n)
    (C : Strict H D)
    (Ctest : ∀ m v z,C.test m v z ↔
      PackCheck (M.run (Env.at x m)) (min (bits v) (bits (t.run (Env.at x m)))) z
        (fun i w=>w<A.bound.run (push i (Env.at x m)) ∧ A.check (push i (Env.at x m)) w=true)) :
    (Normal.allN o t M A).holds x ↔
      ∀ i : H.Value, H.U.mem (fun m=>i.val m<bits (t.run (Env.at x m))) → A.holds (push i x) := by
  constructor
  · rintro ⟨z,hz⟩ i hi
    let w : H.Value := ⟨fun m=>digit (M.run (Env.at x m)) (z.val m) (i.val m),
      o.digitRep (M.closed x) z.property i.property (t.closed x)
        (H.U.mono (fun _ h=>Nat.le_of_lt h) hi)⟩
    refine ⟨w,H.U.mono (fun m h=>?_) (H.U.inter hz hi)⟩
    have hp := (Normal.all_check o t M A _ _).mp h.1
    simpa only [push_at] using hp.2 (i.val m) h.2
  · intro hall
    let T:= t.value x
    let B:= M.value x
    let R:= fun m i w => w<A.bound.run (push i (Env.at x m)) ∧ A.check (push i (Env.at x m)) w=true
    have hB : H.U.mem (fun m=>0<B.val m) := H.U.mono (fun m _=>positive _) H.U.whole
    have row : ∀ i : H.Value, H.U.mem (fun m=>i.val m<bits (T.val m)) →
        ∃ w : H.Value,H.U.mem (fun m=>w.val m < B.val m ∧ R m (i.val m) (w.val m)) := by
      intro i hi
      obtain ⟨w,hw⟩ := hall i hi
      refine ⟨w,H.U.mono (fun m h=>?_) (H.U.inter hi hw)⟩
      rw [push_at] at h
      exact ⟨Nat.lt_of_lt_of_le h.2.1 (major _ _ h.1),h.2⟩
    obtain ⟨z,hz⟩ := sharply_bounded_collection o.toPackOps T B hB R row C Ctest
    exact ⟨z,H.U.mono (fun m h=>(Normal.all_check o t M A _ _).mpr h) hz⟩

#print axioms Normal.ofSharp_correct
#print axioms Normal.and_correct
#print axioms Normal.or_correct
#print axioms Normal.exists_correct
#print axioms Normal.all_correct
end G2420
