import Normalize
namespace G2420
open Hull

/-- Positive Sigma syntax: sharp formulas (including sharp negations),
conjunction, disjunction, bounded existential and sharply bounded universal.
Quantifier majorants are concrete externally fixed polynomial-length terms. -/
inductive Sigma (H : Hull) : Nat → Type
 | sharp {n} : Sharp H n → Sigma H n
 | and {n} : Sigma H n → Sigma H n → Sigma H n
 | or {n} : Sigma H n → Sigma H n → Sigma H n
 | someLE {n} : Term H n → Term H n → Sigma H (n+1) → Sigma H n
 | allLen {n} : Term H n → Term H n → Sigma H (n+1) → Sigma H n

def Term.inclusive (o : ArithOps H) (t : Term H n) : Term H n :=
  Term.addOne (Term.prod o (Term.const 2) t)

theorem bits_inclusive (x : Nat) : bits (2*x+1) = bits x+1 := by
  have h := bits_half (2*x+1) (by omega)
  have hd : (2*x+1)/2=x := by omega
  rw [hd] at h
  have hp : bits (2*x+1)>0 := by rw [bits]; simp
  omega

def Sigma.normal (o : ArithOps H) : {n : Nat} → Sigma H n → Normal H n
 | _, .sharp p => Normal.ofSharp p
 | _, .and p q => Normal.andN o (p.normal o) (q.normal o)
 | _, .or p q => Normal.orN o (p.normal o) (q.normal o)
 | _, .someLE t M p => Normal.existsN o t M (p.normal o)
 | _, .allLen t M p => Normal.allN o (Term.inclusive o t) M (p.normal o)

def Sigma.holds : {n : Nat} → Sigma H n → Env H n → Prop
 | _, .sharp p,x => p.holds x
 | _, .and p q,x => p.holds x ∧ q.holds x
 | _, .or p q,x => p.holds x ∨ q.holds x
 | _, .someLE t _ p,x => ∃ y : H.Value,H.U.mem (fun m=>y.val m≤t.run (Env.at x m)) ∧ p.holds (push y x)
 | _, .allLen t _ p,x => ∀ y : H.Value,H.U.mem (fun m=>y.val m≤bits (t.run (Env.at x m))) → p.holds (push y x)

/-- Explicit per-quantifier syntactic compiler obligations for collection.
They concern standard finite predicates, not logical satisfaction, PIND,
or existence of a pack in the model. -/
def Sigma.compiled (o : ArithOps H) (D : Solver H) : {n : Nat} → Sigma H n → Prop
 | _, .sharp _ => True
 | _, .and p q => p.compiled o D ∧ q.compiled o D
 | _, .or p q => p.compiled o D ∧ q.compiled o D
 | _, .someLE t M p => p.compiled o D ∧
      ∀ x y, y≤t.run x → (p.normal o).bound.run (push y x)≤M.run x
 | _, .allLen t M p => p.compiled o D ∧
      (∀ x y, y≤bits (t.run x) → (p.normal o).bound.run (push y x)≤M.run x) ∧
      (∀ x,M.run x>0) ∧
      ∀ x : Env H _, ∃ C : Strict H D, ∀ m v z, C.test m v z ↔
        PackCheck (M.run (Env.at x m))
          (min (bits v) (bits ((Term.inclusive o t).run (Env.at x m)))) z
          (fun i w=>w<(p.normal o).bound.run (push i (Env.at x m)) ∧
            (p.normal o).check (push i (Env.at x m)) w=true)

theorem Sigma.inclusive_run (o : ArithOps H) (t : Term H n) (x : Args n) :
  bits ((Term.inclusive o t).run x)=bits (t.run x)+1 := by
  exact bits_inclusive _

theorem Sigma.normalize_correct (o : ArithOps H) (D : Solver H) :
 {n : Nat} → (p : Sigma H n) → p.compiled o D → (x : Env H n) →
 (p.normal o).holds x ↔ p.holds x
 | _, .sharp p,_,x => Normal.ofSharp_correct p x
 | _, .and p q,h,x => by
    change (Normal.andN o (p.normal o) (q.normal o)).holds x ↔ p.holds x ∧ q.holds x
    rw [Normal.and_correct, p.normalize_correct o D h.1, q.normalize_correct o D h.2]
 | _, .or p q,h,x => by
    change (Normal.orN o (p.normal o) (q.normal o)).holds x ↔ p.holds x ∨ q.holds x
    rw [Normal.or_correct, p.normalize_correct o D h.1, q.normalize_correct o D h.2]
 | _, .someLE t M p,h,x => by
    change (Normal.existsN o t M (p.normal o)).holds x ↔ _
    rw [Normal.exists_correct o t M (p.normal o) h.2]
    simp only [Sigma.holds, p.normalize_correct o D h.1]
 | _, .allLen t M p,h,x => by
    change (Normal.allN o (Term.inclusive o t) M (p.normal o)).holds x ↔ _
    obtain ⟨C,hC⟩ := h.2.2.2 x
    have major : ∀ u y, y<bits ((Term.inclusive o t).run u) → (p.normal o).bound.run (push y u)≤M.run u := by
      intro u y hy
      rw [Sigma.inclusive_run] at hy
      exact h.2.1 _ _ (by omega)
    rw [Normal.all_correct o (Term.inclusive o t) M (p.normal o) major h.2.2.1 x C hC]
    simp only [Sigma.holds, Sigma.inclusive_run, Nat.lt_succ_iff, p.normalize_correct o D h.1]

/-- Full positive Sigma PIND in the represented model. This derives the
logical induction schema for every grammar tree from native Cook maps for
its explicitly built tests and the concrete collection construction. -/
theorem Sigma.full_PIND {H : Hull} {D : Solver H}
    (o : ArithOps H) (p : Sigma H (n+1)) (h : p.compiled o D) (x : Env H n)
    (A : Strict H D)
    (test : ∀ m v w,A.test m v w ↔
       w<(p.normal o).bound.run (push v (Env.at x m)) ∧
       (p.normal o).check (push v (Env.at x m)) w=true)
    (base : p.holds (push H.zero x))
    (step : ∀ v : H.Value,p.holds (push (H.halfV v) x) → p.holds (push v x)) :
    ∀ v : H.Value,p.holds (push v x) := by
  have eq (v : H.Value) : A.holds v ↔ p.holds (push v x) := by
    rw [← p.normalize_correct o D h]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨w,H.U.mono (fun m hh=>by simpa only [push_at] using (test m _ _).mp hh) hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨w,H.U.mono (fun m hh=>(test m _ _).mpr (by simpa only [push_at] using hh)) hw⟩
  intro v
  exact (eq v).mp (strict_PIND A ((eq H.zero).mpr base)
    (fun u hu=>(eq u).mpr (step u ((eq (H.halfV u)).mp hu))) v)

#print axioms Sigma.normalize_correct
#print axioms Sigma.full_PIND
end G2420
