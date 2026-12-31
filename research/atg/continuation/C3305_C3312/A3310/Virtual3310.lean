import NativeERSound2537
namespace A3310
open NativeERSound2537

def lookup (init added : List Clause) (i : Nat) : Option Clause :=
  if i < init.length then init[i]? else added[i-init.length]?

theorem lookup_exact (init added : List Clause) (i : Nat) :
    lookup init added i = (init++added)[i]? := by
  simp [lookup,List.getElem?_append]

def virtualStep (init : List Clause) (s : State) (r : Record) : Option State := do
  let (n,db) := s
  match r with
  | .extension z a b =>
    if z == n+1 && bounded n [a,b] then
      some (z,db ++ [[(z,false),a],[(z,false),b],[(z,true),flip a,flip b]])
    else none
  | .tautology c =>
    if bounded n c && c.any (fun p => c.contains (flip p)) then some (n,db++[c]) else none
  | .resolution i j p c =>
    let a ← lookup init db i
    let b ← lookup init db j
    if a.contains p && b.contains (flip p) && same (resolve a b p) c && bounded n c then
      some (n,db++[c])
    else none
  | .weakening i c =>
    let a ← lookup init db i
    if subset a c && bounded n c then some (n,db++[c]) else none

def realize (init : List Clause) (s : State) : State := (s.1,init++s.2)

theorem step_exact (init : List Clause) (s : State) (r : Record) :
    step (realize init s) r = (virtualStep init s r).map (realize init) := by
  rcases s with ⟨n,db⟩
  cases r <;> simp only [step,realize,virtualStep,lookup_exact,List.append_assoc]
  · split <;> rfl
  · split <;> rfl
  · rename_i i j p c
    cases hi:(init++db)[i]? with
    | none => rfl
    | some a =>
      cases hj:(init++db)[j]? with
      | none => rfl
      | some b =>
        change (if (a.contains p && b.contains (flip p) && same (resolve a b p) c && bounded n c)=true
            then some (n,init++(db++[c])) else none) =
          (if (a.contains p && b.contains (flip p) && same (resolve a b p) c && bounded n c)=true
            then some (n,db++[c]) else none).map (realize init)
        split <;> rfl
  · rename_i i c
    cases hi:(init++db)[i]? with
    | none => rfl
    | some a =>
      change (if (subset a c && bounded n c)=true then some (n,init++(db++[c])) else none) =
        (if (subset a c && bounded n c)=true then some (n,db++[c]) else none).map (realize init)
      split <;> rfl

def virtualRun (init : List Clause) (s : State) : List Record → Option State
  | [] => some s
  | r::rs => (virtualStep init s r).bind (fun s' => virtualRun init s' rs)

theorem run_exact (init : List Clause) (s : State) (rs : List Record) :
    run (realize init s) rs = (virtualRun init s rs).map (realize init) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [run,virtualRun,step_exact]
    cases h:virtualStep init s r with
    | none => rfl
    | some s' => simpa [h] using ih s'

/-- Empty terminal acceptance is identical under exact virtual lookup. -/
theorem terminal_exact (init added : List Clause) (i : Nat) :
    lookup init added i = some [] ↔ (init++added)[i]? = some [] := by rw [lookup_exact]

#print axioms lookup_exact
#print axioms step_exact
#print axioms run_exact
#print axioms terminal_exact
end A3310
