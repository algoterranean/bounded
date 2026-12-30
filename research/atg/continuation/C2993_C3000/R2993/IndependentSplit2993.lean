import Std
namespace R2993
variable {W T : Type}
def recovered (Val : W→Prop) (menu : List T) (lift : T→W) :=
    ∃ t ∈ menu, Val (lift t)
-- A valid witness of an independently sampled source relation suffices
-- for the split branch; it is never needed by the visible-lift branch.
theorem either_attack (Val : W→Prop) (Legal : T→Prop)
    (menu : List T) (lift : T→W) (proj : W→T) (w : W)
    (hw : Val w)
    (project : ∀ v,Val v→Legal (proj v))
    (comp : ∀ v,Val v→proj v∈menu→Val (lift (proj v))) :
    recovered Val menu lift ∨ (Legal (proj w) ∧ proj w∉menu) := by
  classical
  by_cases h : proj w ∈ menu
  · exact Or.inl ⟨proj w,h,comp w hw h⟩
  · exact Or.inr ⟨project w hw,h⟩

def successes {S : Type} (b : S→Bool) : List S→Nat
    | [] => 0
    | x::xs => (if b x then 1 else 0)+successes b xs

theorem joint_count {S : Type} (ok a b : S→Bool) (samples : List S)
    (cover : ∀ x ∈ samples,ok x=true→a x=true∨b x=true) :
    successes ok samples ≤ successes a samples + successes b samples := by
  induction samples with
  | nil => simp [successes]
  | cons x xs ih =>
    have hx := cover x (by simp)
    have ht := ih (fun y hy => cover y (by simp [hy]))
    simp only [successes]
    cases hok : ok x <;> cases ha : a x <;> cases hb : b x <;>
      simp_all <;> omega

theorem one_half {a b good : Nat} (h : good ≤ a+b) :
    good ≤ 2*a ∨ good ≤ 2*b := by omega

theorem successes_map {S T : Type} (b : T→Bool) (f : S→T) (l : List S) :
    successes b (l.map f)=successes (fun x => b (f x)) l := by
  induction l <;> simp_all [successes]

-- Exact finite probability numerator for choosing either algorithm by
-- an independent fair bit; denominator twice original sample count.
theorem randomized_choice_bound {S : Type} (ok a b : S→Bool) (samples : List S)
    (cover : ∀ x ∈ samples,ok x=true→a x=true∨b x=true) :
    successes ok samples ≤
      successes (fun x : Bool×S => if x.1 then a x.2 else b x.2)
        (samples.map (fun s => (true,s))) +
      successes (fun x : Bool×S => if x.1 then a x.2 else b x.2)
        (samples.map (fun s => (false,s))) := by
  rw [successes_map,successes_map]
  simpa using joint_count ok a b samples cover
#print axioms either_attack
#print axioms joint_count
#print axioms one_half
#print axioms randomized_choice_bound
end R2993
