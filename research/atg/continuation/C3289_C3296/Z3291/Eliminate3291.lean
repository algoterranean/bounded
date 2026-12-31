import Std
namespace ATG.Eliminate3291
variable {A S:Type}

/-- Exact join and projection at an elimination cell.  Arguments
separate the paid separator value from the eliminated local choice. -/
def eliminate (domain:List A)(factors:List (S→A→Bool))(s:S) : Bool :=
  domain.any (fun a=>factors.all (fun f=>f s a))

theorem eliminate_exact (domain:List A)(factors:List (S→A→Bool))(s:S) :
    eliminate domain factors s=true ↔
      ∃ a∈domain,∀ f∈factors,f s a=true := by
  simp [eliminate,List.any_eq_true,List.all_eq_true]

/-- Factors not touching this variable can be postponed exactly. -/
theorem elimination_step (domain:List A)(fs:List (S→A→Bool))
    (rest:S→Prop)(s:S) :
    (rest s ∧ eliminate domain fs s=true) ↔
      ∃ a∈domain,rest s∧∀ f∈fs,f s a=true := by
  rw [eliminate_exact]
  constructor
  · rintro ⟨hr,a,ha,hf⟩
    exact ⟨a,ha,hr,hf⟩
  · rintro ⟨a,ha,hr,hf⟩
    exact ⟨hr,a,ha,hf⟩

def good (choices:List A)(pred:A→Bool) : Option A :=
  choices.find? pred

theorem chosen_good (choices:List A)(pred:A→Bool)(a:A)
    (h:good choices pred=some a) : a∈choices ∧ pred a=true := by
  exact ⟨List.mem_of_find?_eq_some h,List.find?_some h⟩

/-- Collection from an actual represented finite selector:
no appeal to the stronger internal collection scheme. -/
theorem collected {X W:Type}(xs:List X)(sel:X→W)(V:X→W→Prop)
    (h:∀ x∈xs,V x (sel x)) :
    ∀ p∈xs.map (fun x=>(x,sel x)),V p.1 p.2 := by
  intro p hp
  obtain ⟨x,hx,he⟩:=List.mem_map.mp hp
  cases he
  exact h x hx

#print axioms eliminate_exact
#print axioms elimination_step
#print axioms chosen_good
#print axioms collected
end ATG.Eliminate3291
