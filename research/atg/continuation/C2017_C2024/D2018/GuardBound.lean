import Std
namespace D2018
inductive Mode where | out | inside | first | stroke | bad deriving DecidableEq, Repr

def step : Mode → Nat → Mode
  | .out,0 => .inside
  | .inside,1 => .out
  | .inside,2 => .first
  | .inside,3 => .first
  | .first,4 => .stroke
  | .stroke,4 => .stroke
  | .stroke,5 => .inside
  | _,_ => .bad

def run (m : Mode) : List Nat → Mode
  | [] => m
  | x::xs => run (step m x) xs
def lit (v : Nat × Bool) : List Nat :=
  [if v.2 then 2 else 3] ++ List.replicate (v.1+1) 4 ++ [5]
def clause (C : List (Nat × Bool)) : List Nat := [0] ++ C.flatMap lit ++ [1]
def formula (F : List (List (Nat × Bool))) : List Nat := F.flatMap clause

theorem run_append (m : Mode) (a b : List Nat) : run m (a++b)=run (run m a) b := by
  induction a generalizing m with
  | nil => rfl
  | cons x xs ih => simp [run,ih]

theorem stroke_run (n : Nat) : run .stroke (List.replicate n 4)=.stroke := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,List.replicate_succ,step,ih]

theorem lit_run (v : Nat × Bool) : run .inside (lit v)=.inside := by
  obtain ⟨n,b⟩:=v
  cases b <;> simp [lit,run_append,List.replicate_succ,run,step,stroke_run]

theorem lits_run (C : List (Nat × Bool)) : run .inside (C.flatMap lit)=.inside := by
  induction C with
  | nil => rfl
  | cons a C ih => simp [List.flatMap_cons,run_append,lit_run,ih]

theorem clause_run (C : List (Nat × Bool)) : run .out (clause C)=.out := by
  simp [clause,run_append,run,step,lits_run]

theorem formula_run (F : List (List (Nat × Bool))) : run .out (formula F)=.out := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    change run .out (clause C ++ formula F)=.out
    rw [run_append,clause_run,ih]

theorem guard_time_degree (n t : Nat) (ht : t ≤ 602*(n+2)^2) : t ≤ (n+2)^12 := by
  have h : 602 ≤ (n+2)^10 :=
    Nat.le_trans (by decide : 602 ≤ (2:Nat)^10) (Nat.pow_le_pow_left (by omega) 10)
  calc
    t ≤ 602*(n+2)^2 := ht
    _ ≤ (n+2)^10*(n+2)^2 := Nat.mul_le_mul_right _ h
    _ = (n+2)^12 := by rw [←Nat.pow_add]

theorem no_transport (ValF ValK : Prop) (forward : ValF → ValK) (noK : ¬ValK) : ¬ValF :=
  fun v => noK (forward v)

theorem yes_transport {α β : Type} (ValF : α→Prop) (ValK : β→Prop)
    (B : β→α) (back : ∀ z, ValK z → ValF (B z)) (z : β) (h : ValK z) :
    ∃ w, ValF w := ⟨B z,back z h⟩

#print axioms run_append
#print axioms stroke_run
#print axioms lit_run
#print axioms lits_run
#print axioms clause_run
#print axioms formula_run
#print axioms guard_time_degree
#print axioms no_transport
#print axioms yes_transport
end D2018
