import Collection
namespace G2420
open Hull

abbrev Args (n : Nat) := Fin n → Nat
abbrev Env (H : Hull) (n : Nat) := Fin n → H.Value

def Env.at (x : Env H n) (m : Nat) : Args n := fun i => (x i).val m

def push (v : α) (x : Fin n → α) : Fin (n+1) → α := Fin.cases v x

theorem push_at (x : Env H n) (v : H.Value) (m : Nat) :
    Env.at (push v x) m = push (v.val m) (Env.at x m) := by
  funext j
  cases j using Fin.cases <;> rfl

/-- Each term denotes one externally fixed ordinary numerical function,
provided with the representability of that function on the chosen hull.
This represents the interface to the archival formed FP code language. -/
structure Term (H : Hull) (n : Nat) where
  run : Args n → Nat
  closed : ∀ x : Env H n, H.rep (fun m => run (Env.at x m))

def Term.value (t : Term H n) (x : Env H n) : H.Value :=
  ⟨fun m => t.run (Env.at x m),t.closed x⟩

/-- Standard bounded formula syntax, preserving sharply bounded quantifier
bounds as the actual binary lengths of formed terms. An atom is the
characteristic predicate of a fixed named FP relation. -/
inductive Sharp (H : Hull) : Nat → Type
  | atom {n} (test : Args n → Bool) : Sharp H n
  | neg {n} : Sharp H n → Sharp H n
  | and {n} : Sharp H n → Sharp H n → Sharp H n
  | or {n} : Sharp H n → Sharp H n → Sharp H n
  | someLen {n} : Term H n → Sharp H (n+1) → Sharp H n
  | allLen {n} : Term H n → Sharp H (n+1) → Sharp H n

def Sharp.std : {n : Nat} → Sharp H n → Args n → Prop
  | _, .atom test, x => test x = true
  | _, .neg p, x => ¬p.std x
  | _, .and p q, x => p.std x ∧ q.std x
  | _, .or p q, x => p.std x ∨ q.std x
  | _, .someLen t p, x => ∃ y ≤ bits (t.run x), p.std (push y x)
  | _, .allLen t p, x => ∀ y ≤ bits (t.run x), p.std (push y x)

/-- Logical satisfaction over represented binary numbers; the quantifier
cases are internal actual witness existence, not pointwise ambient tests. -/
def Sharp.holds : {n : Nat} → Sharp H n → Env H n → Prop
  | _, .atom test, x => H.U.mem (fun m => test (Env.at x m) = true)
  | _, .neg p, x => ¬p.holds x
  | _, .and p q, x => p.holds x ∧ q.holds x
  | _, .or p q, x => p.holds x ∨ q.holds x
  | _, .someLen t p, x => ∃ y : H.Value, H.U.mem (fun m => y.val m ≤ bits (t.run (Env.at x m))) ∧ p.holds (push y x)
  | _, .allLen t p, x => ∀ y : H.Value, H.U.mem (fun m => y.val m ≤ bits (t.run (Env.at x m))) → p.holds (push y x)

theorem Sharp.coord : {n : Nat} → (p : Sharp H n) → (x : Env H n) →
    p.holds x ↔ H.U.mem (fun m => p.std (Env.at x m))
  | _, .atom _, _ => Iff.rfl
  | _, .neg p, x => by
      simp only [Sharp.holds,Sharp.std,p.coord]
      exact ⟨H.U.neg_of_not,fun h hn => H.U.not_both hn h⟩
  | _, .and p q, x => by
      simp only [Sharp.holds,Sharp.std,p.coord,q.coord]
      exact ⟨fun h=>H.U.inter h.1 h.2,fun h=>⟨H.U.mono (fun _ e=>e.1) h,H.U.mono (fun _ e=>e.2) h⟩⟩
  | _, .or p q, x => by
      simp only [Sharp.holds,Sharp.std,p.coord,q.coord]
      constructor
      · rintro (h|h)
        · exact H.U.mono (fun _ e=>Or.inl e) h
        · exact H.U.mono (fun _ e=>Or.inr e) h
      · intro h
        rcases H.U.split (fun m=>p.std (Env.at x m)) with hp|hp
        · exact Or.inl hp
        · exact Or.inr (H.U.mono (fun _ e=>e.1.resolve_left e.2) (H.U.inter h hp))
  | _, .someLen t p, x => by
      simp only [Sharp.holds,Sharp.std,p.coord,push_at]
      constructor
      · rintro ⟨y,hy,hp⟩
        exact H.U.mono (fun m a=>⟨y.val m,a.1,a.2⟩) (H.U.inter hy hp)
      · intro h
        obtain ⟨ys,hy⟩ := H.U.exists_choice h
        have bound := H.U.mono (fun _ h=>h.1) hy
        let Y : H.Value := ⟨ys,H.small (t.closed x) bound⟩
        exact ⟨Y,bound,H.U.mono (fun _ e=>e.2) hy⟩
  | _, .allLen t p, x => by
      simp only [Sharp.holds,Sharp.std,p.coord,push_at]
      constructor
      · intro h
        apply Classical.byContradiction
        intro bad
        have hn := H.U.neg_of_not bad
        have he : H.U.mem (fun m => ∃ y, y ≤ bits (t.run (Env.at x m)) ∧ ¬p.std (push y (Env.at x m))) := by
          apply H.U.mono _ hn
          intro m hm
          exact Classical.byContradiction (fun h => hm (fun j hj=>Classical.byContradiction (fun hn=>h ⟨j,hj,hn⟩)))
        obtain ⟨ys,hy⟩ := H.U.exists_choice he
        have bound := H.U.mono (fun _ h=>h.1) hy
        let Y : H.Value := ⟨ys,H.small (t.closed x) bound⟩
        exact H.U.not_both (h Y bound) (H.U.mono (fun _ h=>h.2) hy)
      · intro h y hy
        exact H.U.mono (fun _ e=>e.1 _ e.2) (H.U.inter h hy)

def Sharp.check : {n : Nat} → Sharp H n → Args n → Bool
  | _, .atom test, x => test x
  | _, .neg p, x => !p.check x
  | _, .and p q, x => p.check x && q.check x
  | _, .or p q, x => p.check x || q.check x
  | _, .someLen t p, x => (List.range (bits (t.run x) + 1)).any (fun y => p.check (push y x))
  | _, .allLen t p, x => (List.range (bits (t.run x) + 1)).all (fun y => p.check (push y x))

theorem Sharp.check_correct : {n:Nat} → (p : Sharp H n) → ∀ x, p.check x=true ↔ p.std x
  | _, .atom _, _ => Iff.rfl
  | _, .neg p, x => by
    simp only [check,std,Bool.not_eq_true,←p.check_correct x]
    cases p.check x <;> decide
  | _, .and p q, x => by simp only [check,std,Bool.and_eq_true,p.check_correct,q.check_correct]
  | _, .or p q, x => by simp only [check,std,Bool.or_eq_true,p.check_correct,q.check_correct]
  | _, .someLen t p, x => by
    simp only [check,std,List.any_eq_true,List.mem_range,p.check_correct]
    constructor
    · rintro ⟨y,hy,h⟩; exact ⟨y,by omega,h⟩
    · rintro ⟨y,hy,h⟩; exact ⟨y,by omega,h⟩
  | _, .allLen t p, x => by
    simp only [check,std,List.all_eq_true,List.mem_range,p.check_correct]
    constructor
    · intro h y hy; exact h y (by omega)
    · intro h y hy; exact h y (by omega)

/-- One binary bisection step preserves a true/false bracket. It uses
binary numeric halving; recursion depth is the paid bit length. -/
def bisect (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, l, _ => l
  | fuel+1, l, r =>
    if r ≤ l+1 then l
    else
      let mid := l + (r-l)/2
      if test mid then bisect test fuel mid r else bisect test fuel l mid

theorem bisect_correct (test : Nat → Bool) (fuel l r : Nat)
    (hlt : l < r) (bound : r-l ≤ 2^fuel)
    (hl : test l=true) (hr : test r=false) :
    let k := bisect test fuel l r
    l ≤ k ∧ k<r ∧ test k=true ∧ test (k+1)=false := by
  induction fuel generalizing l r with
  | zero =>
    simp only [bisect]
    have e : r=l+1 := by simp at bound; omega
    exact ⟨Nat.le_refl _,hlt,hl,e ▸ hr⟩
  | succ f ih =>
    by_cases hstop : r ≤ l+1
    · have e : r=l+1 := by omega
      simp only [bisect,if_pos hstop]
      exact ⟨Nat.le_refl _,hlt,hl,e ▸ hr⟩
    · simp only [bisect,if_neg hstop]
      let mid := l+(r-l)/2
      have hmidl : l<mid := by dsimp [mid]; omega
      have hmidr : mid<r := by dsimp [mid]; omega
      have hL : mid-l≤2^f := by
        rw [Nat.pow_succ] at bound
        dsimp [mid]
        omega
      have hR : r-mid≤2^f := by
        rw [Nat.pow_succ] at bound
        dsimp [mid]
        omega
      change (let k := if test mid = true then bisect test f mid r else bisect test f l mid;
        l≤k ∧ k<r ∧ test k=true ∧ test (k+1)=false)
      cases he : test mid
      · simp only [Bool.false_eq_true,if_false]
        obtain ⟨h1,h2,h3,h4⟩ := ih l mid hmidl hL hl he
        exact ⟨h1,by omega,h3,h4⟩
      · simp only [if_true]
        obtain ⟨h1,h2,h3,h4⟩ := ih mid r hmidr hR he hr
        exact ⟨by omega,h2,h3,h4⟩

theorem bits_upper (t : Nat) : t ≤ 2^bits t := by
  by_cases h : t=0
  · simp [h]
  · simp only [bits,if_neg h]
    exact Nat.le_of_lt Nat.lt_log2_self

/-- Sharp ordinary IND. The extra closure hypothesis is representation
under the explicit fixed bisection program, not any induction scheme.
Its loop count is bounded by bits(endpoint); check is a fixed finite
sharp syntax recursion, so the interface is to formed FP code. -/
theorem sharp_ordinary_IND {H : Hull} {n : Nat} (p : Sharp H (n+1)) (x : Env H n)
    (bisectRep : ∀ t : H.Value, H.rep (fun m => bisect (fun y => p.check (push y (Env.at x m)))
      (bits (t.val m)) 0 (t.val m)))
    (base : p.holds (push H.zero x))
    (step : ∀ y : H.Value, p.holds (push y x) →
      p.holds (push ⟨fun m=>y.val m+1,H.succ y.property⟩ x)) :
    ∀ t : H.Value, p.holds (push t x) := by
  intro t
  apply Classical.byContradiction
  intro bad
  have hb := (p.coord _).mp base
  have hn := H.U.neg_of_not (fun h=>bad ((p.coord _).mpr h))
  let k : H.Value := ⟨_,bisectRep t⟩
  have hx : H.U.mem (fun m => p.std (push (k.val m) (Env.at x m)) ∧
      ¬p.std (push (k.val m+1) (Env.at x m))) := by
    apply H.U.mono _ (H.U.inter hb hn)
    intro m hm
    simp only [push_at,zero] at hm
    have ht : 0 < t.val m := by
      by_cases e : t.val m = 0
      · rw [e] at hm
        exact False.elim (hm.2 hm.1)
      · omega
    have hl := (p.check_correct _).mpr hm.1
    have hr : p.check (push (t.val m) (Env.at x m))=false := by
      cases h : p.check (push (t.val m) (Env.at x m))
      · rfl
      · exact False.elim (hm.2 ((p.check_correct _).mp h))
    have h := bisect_correct (fun y=>p.check (push y (Env.at x m))) (bits (t.val m)) 0 (t.val m) ht
      (by simpa using bits_upper (t.val m)) hl hr
    exact ⟨(p.check_correct _).mp h.2.2.1,fun hp => Bool.noConfusion (((p.check_correct _).mpr hp).symm.trans h.2.2.2)⟩
  have hyes : p.holds (push k x) := (p.coord _).mpr (H.U.mono (fun m h=>by simpa only [push_at] using h.1) hx)
  have hnext := (p.coord _).mp (step k hyes)
  exact H.U.not_both (H.U.mono (fun m h=>by simpa only [push_at] using h) hnext)
    (H.U.mono (fun _ h=>h.2) hx)

#print axioms Sharp.coord
#print axioms Sharp.check_correct
#print axioms bisect_correct
#print axioms sharp_ordinary_IND
end G2420
