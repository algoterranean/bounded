import PNP.Intuitionistic.BoundedSearch

/-! A concrete typed program domain for the realizability construction.

There is deliberately no constant for an arbitrary Lean function. Unit and
products keep the realizer tuples explicit. In addition to feasible arithmetic
and length-limited recursion, the language includes bounded exhaustive search.
That extension is NOT claimed to run in polynomial time. `FeasibleLength`
proves polynomial output lengths for every closed first-order term, including
the search extension. The historical filename does not assert time feasibility.
-/
namespace PNP.Intuitionistic

inductive Ty where
  | nat | unit
  | prod : Ty → Ty → Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

@[reducible] def Ty.Val : Ty → Type
  | .nat => Nat
  | .unit => Unit
  | .prod a b => a.Val × b.Val
  | .arr a b => a.Val → b.Val

def bitLength (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem bitLength_mono {m n : Nat} (h : m ≤ n) : bitLength m ≤ bitLength n := by
  unfold bitLength
  split
  · omega
  · split
    · omega
    · rename_i hm hn
      exact Nat.add_le_add_right ((Nat.le_log2 hn).mpr
        (Nat.le_trans (Nat.log2_self_le hm) h)) 1

/-- Cook--Urquhart's length check, expressed by comparison of binary lengths. -/
def lengthClip (value bound : Nat) : Nat :=
  if bitLength value ≤ bitLength bound then value else bound

theorem lengthClip_eq {value bound : Nat} (h : value ≤ bound) :
    lengthClip value bound = value := by
  exact if_pos (bitLength_mono h)

def limitedRec (base : Nat) (step : Nat → Nat → Nat) (bound : Nat → Nat)
    (n : Nat) : Nat :=
  if h : n = 0 then base
  else lengthClip (step n (limitedRec base step bound (n / 2))) (bound n)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

@[simp] theorem limitedRec_zero (b F t) : limitedRec b F t 0 = b := by
  rw [limitedRec]; simp

theorem limitedRec_pos (b F t n) (h : n ≠ 0) :
    limitedRec b F t n = lengthClip (F n (limitedRec b F t (n / 2))) (t n) := by
  rw [limitedRec]; simp [h]

inductive Prim : Ty → Type where
  | add : Prim (.arr .nat (.arr .nat .nat))
  | mul : Prim (.arr .nat (.arr .nat .nat))
  | min : Prim (.arr .nat (.arr .nat .nat))
  | half : Prim (.arr .nat .nat)
  | len : Prim (.arr .nat .nat)
  | smash : Prim (.arr .nat (.arr .nat .nat))
  | equal : Prim (.arr .nat (.arr .nat .nat))
  | le : Prim (.arr .nat (.arr .nat .nat))
  | lrec : Prim (.arr .nat (.arr (.arr .nat (.arr .nat .nat))
      (.arr (.arr .nat .nat) (.arr .nat .nat))))
  | search : Prim (.arr (.arr .nat .nat) (.arr .nat .nat))

def Prim.eval {a : Ty} : Prim a → a.Val
  | .add => Nat.add
  | .mul => Nat.mul
  | .min => Nat.min
  | .half => fun n => n / 2
  | .len => bitLength
  | .smash => fun m n => 2 ^ (bitLength m * bitLength n)
  | .equal => fun m n => if m = n then 0 else 1
  | .le => fun m n => if m ≤ n then 0 else 1
  | .lrec => limitedRec
  | .search => boundedSearch

inductive Var : List Ty → Ty → Type where
  | here : Var (a :: Γ) a
  | there : Var Γ a → Var (b :: Γ) a

abbrev Env (Γ : List Ty) := ∀ {a}, Var Γ a → a.Val

def Env.nil : Env [] := fun v => nomatch v
def Env.cons {a : Ty} {Γ : List Ty} (x : a.Val) (ρ : Env Γ) : Env (a :: Γ)
  | _, .here => x
  | _, .there v => ρ v

inductive Term : List Ty → Ty → Type where
  | var : Var Γ a → Term Γ a
  | num : Nat → Term Γ .nat
  | unit : Term Γ .unit
  | prim : Prim a → Term Γ a
  | pair : Term Γ a → Term Γ b → Term Γ (.prod a b)
  | fst : Term Γ (.prod a b) → Term Γ a
  | snd : Term Γ (.prod a b) → Term Γ b
  | lam : Term (a :: Γ) b → Term Γ (.arr a b)
  | app : Term Γ (.arr a b) → Term Γ a → Term Γ b
  | cond : Term Γ .nat → Term Γ a → Term Γ a → Term Γ a

variable {a b c : Ty} {Γ Δ : List Ty}

def Term.eval {Γ : List Ty} {a : Ty} : Term Γ a → Env Γ → a.Val
  | .var v, ρ => ρ v
  | .num n, _ => n
  | .unit, _ => ()
  | .prim p, _ => p.eval
  | .pair s t, ρ => (s.eval ρ, t.eval ρ)
  | .fst t, ρ => (t.eval ρ).1
  | .snd t, ρ => (t.eval ρ).2
  | .lam t, ρ => fun x => t.eval (ρ.cons x)
  | .app f t, ρ => f.eval ρ (t.eval ρ)
  | .cond c s t, ρ => if c.eval ρ = 0 then s.eval ρ else t.eval ρ

abbrev Ren (Γ Δ : List Ty) := ∀ {a}, Var Γ a → Var Δ a

def Ren.lift (r : Ren Γ Δ) : Ren (a :: Γ) (a :: Δ)
  | _, .here => .here
  | _, .there v => .there (r v)

def Term.rename {Γ Δ : List Ty} {a : Ty} (r : Ren Γ Δ) : Term Γ a → Term Δ a
  | .var v => .var (r v)
  | .num n => .num n
  | .unit => .unit
  | .prim p => .prim p
  | .pair s t => .pair (s.rename r) (t.rename r)
  | .fst t => .fst (t.rename r)
  | .snd t => .snd (t.rename r)
  | .lam t => .lam (t.rename r.lift)
  | .app f t => .app (f.rename r) (t.rename r)
  | .cond c s t => .cond (c.rename r) (s.rename r) (t.rename r)

theorem Term.eval_rename (t : Term Γ a) (r : Ren Γ Δ) (ρ : Env Δ) :
    (t.rename r).eval ρ = t.eval (fun v => ρ (r v)) := by
  induction t generalizing Δ with
  | var | num | unit | prim => rfl
  | pair s t ihs iht => simp only [rename, eval, ihs, iht]
  | fst t ih | snd t ih => simp only [rename, eval, ih]
  | app f t ihf iht => simp only [rename, eval, ihf, iht]
  | cond c s t ihc ihs iht => simp only [rename, eval, ihc, ihs, iht]
  | lam t ih =>
      funext x
      change (t.rename r.lift).eval (ρ.cons x) =
        t.eval (Env.cons x (fun v => ρ (r v)))
      rw [ih]
      congr 1
      funext b v
      cases v <;> rfl

def Term.weaken (t : Term Γ a) : Term (b :: Γ) a := t.rename Var.there

@[simp] theorem Term.eval_weaken (t : Term Γ a) (ρ : Env Γ) (x : b.Val) :
    t.weaken.eval (ρ.cons x) = t.eval ρ := by
  exact t.eval_rename _ _

abbrev Sub (Γ Δ : List Ty) := ∀ {a}, Var Γ a → Term Δ a

def Sub.lift (s : Sub Γ Δ) : Sub (a :: Γ) (a :: Δ)
  | _, .here => .var .here
  | _, .there v => (s v).weaken

def Term.subst {Γ Δ : List Ty} {a : Ty} (s : Sub Γ Δ) : Term Γ a → Term Δ a
  | .var v => s v
  | .num n => .num n
  | .unit => .unit
  | .prim p => .prim p
  | .pair u v => .pair (u.subst s) (v.subst s)
  | .fst t => .fst (t.subst s)
  | .snd t => .snd (t.subst s)
  | .lam t => .lam (t.subst s.lift)
  | .app f t => .app (f.subst s) (t.subst s)
  | .cond c u v => .cond (c.subst s) (u.subst s) (v.subst s)

theorem Term.eval_subst (t : Term Γ a) (s : Sub Γ Δ) (ρ : Env Δ) :
    (t.subst s).eval ρ = t.eval (fun v => (s v).eval ρ) := by
  induction t generalizing Δ with
  | var | num | unit | prim => rfl
  | pair u v ihu ihv => simp only [subst, eval, ihu, ihv]
  | fst t ih | snd t ih => simp only [subst, eval, ih]
  | app f t ihf iht => simp only [subst, eval, ihf, iht]
  | cond c u v ihc ihu ihv => simp only [subst, eval, ihc, ihu, ihv]
  | lam t ih =>
      funext x
      change (t.subst s.lift).eval (ρ.cons x) =
        t.eval (Env.cons x (fun v => (s v).eval ρ))
      rw [ih]
      congr 1
      funext b v
      cases v with
      | here => rfl
      | there v => exact (s v).eval_weaken ρ x

def Term.default {Γ : List Ty} : (a : Ty) → Term Γ a
  | .nat => .num 0
  | .unit => .unit
  | .prod a b => .pair (default a) (default b)
  | .arr _ b => .lam (default b)

/-- Membership in the actual closed-term domain, not in all function spaces. -/
def InH {a : Ty} (x : a.Val) : Prop := ∃ t : Term [] a, t.eval Env.nil = x

abbrev H (a : Ty) := { x : a.Val // InH x }

def H.ofTerm (t : Term [] a) : H a := ⟨t.eval Env.nil, t, rfl⟩
def H.num (n : Nat) : H .nat := ofTerm (.num n)
def H.unit : H .unit := ofTerm .unit
def H.default (a : Ty) : H a := ofTerm (Term.default a)

noncomputable def H.code (x : H a) : Term [] a := Classical.choose x.property
@[simp] theorem H.eval_code (x : H a) : x.code.eval Env.nil = x.val :=
  Classical.choose_spec x.property

noncomputable def H.app (f : H (.arr a b)) (x : H a) : H b :=
  ⟨f.val x.val, by
    refine ⟨.app f.code x.code, ?_⟩
    simp only [Term.eval, eval_code]⟩

noncomputable def H.pair (x : H a) (y : H b) : H (.prod a b) :=
  ⟨(x.val, y.val), by
    refine ⟨.pair x.code y.code, ?_⟩
    simp only [Term.eval, eval_code]⟩

noncomputable def H.fst (x : H (.prod a b)) : H a :=
  ⟨x.val.1, by
    refine ⟨.fst x.code, ?_⟩
    simp only [Term.eval, eval_code]⟩

noncomputable def H.snd (x : H (.prod a b)) : H b :=
  ⟨x.val.2, by
    refine ⟨.snd x.code, ?_⟩
    simp only [Term.eval, eval_code]⟩

noncomputable def H.cond (n : Nat) (x y : H a) : H a :=
  ⟨if n = 0 then x.val else y.val, by
    refine ⟨.cond (.num n) x.code y.code, ?_⟩
    simp only [Term.eval, eval_code]⟩

noncomputable def H.const (x : H b) : H (.arr a b) :=
  ⟨fun _ => x.val, by
    refine ⟨.lam x.code.weaken, ?_⟩
    funext y
    simp only [Term.eval, Term.eval_weaken, eval_code]⟩

/-- Closing all parameters by their closed representatives preserves denotation. -/
theorem inH_eval (t : Term Γ a) (ρ : Env Γ) (hρ : ∀ {b} (v : Var Γ b), InH (ρ v)) :
    InH (t.eval ρ) := by
  classical
  let s : Sub Γ [] := fun v => Classical.choose (hρ v)
  refine ⟨t.subst s, ?_⟩
  rw [Term.eval_subst]
  congr 1
  funext b v
  exact Classical.choose_spec (hρ v)

/-- Lambda closure with closed-program parameters follows from substitution. -/
theorem inH_lambda (body : Term (a :: Γ) b) (ρ : Env Γ)
    (hρ : ∀ {c} (v : Var Γ c), InH (ρ v)) :
    InH (a := .arr a b) (fun x => body.eval (ρ.cons x)) :=
  inH_eval (.lam body) ρ hρ

/-- A finite table is compiled into equality tests and closed branches.
The arbitrary function `f` is used only at the finitely many indices below n. -/
noncomputable def H.table (fallback : H a) (f : Nat → H a) : Nat → H (.arr .nat a)
  | 0 => H.const fallback
  | n + 1 =>
    let previous := H.table fallback f n
    ⟨fun i => if i = n then (f n).val else previous.val i, by
      refine ⟨.lam (.cond (.app (.app (.prim .equal) (.var .here)) (.num n))
        (f n).code.weaken (.app previous.code.weaken (.var .here))), ?_⟩
      funext i
      simp only [Term.eval, Term.eval_weaken, Prim.eval, Env.cons, H.eval_code]
      by_cases h : i = n <;> simp [h]⟩

theorem H.table_lookup (fallback : H a) (f : Nat → H a) (n i : Nat) :
    (H.table fallback f n).val i = if i < n then (f i).val else fallback.val := by
  induction n with
  | zero => simp [H.table, H.const]
  | succ n ih =>
      change (if i = n then (f n).val else (H.table fallback f n).val i) = _
      rw [ih]
      by_cases he : i = n
      · subst i; simp
      · by_cases hl : i < n <;> simp [he, hl, show (i < n + 1 ↔ i < n) by omega]

end PNP.Intuitionistic
