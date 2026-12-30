import Std
namespace A3118

abbrev Map := Nat→Option Nat

inductive Reach (ts : List Map) (seed : List Nat) : Nat→Prop
  | init {x} : x∈seed → Reach ts seed x
  | step {x y f} : Reach ts seed x → f∈ts → f x=some y → Reach ts seed y

def expand (ts : List Map) (xs : List Nat) : List Nat :=
  xs ++ xs.flatMap (fun x=>ts.filterMap (fun f=>f x))

theorem expand_mem (ts : List Map) (xs : List Nat) (y : Nat) :
    y∈expand ts xs ↔ y∈xs ∨ ∃ x∈xs,∃ f∈ts,f x=some y := by
  simp [expand,List.mem_filterMap]

def iterate (ts : List Map) (seed : List Nat) : Nat→List Nat
  | 0=>seed
  | n+1=>expand ts (iterate ts seed n)

theorem iterate_sound (ts : List Map) (seed : List Nat) (n x : Nat)
    (hx : x∈iterate ts seed n) : Reach ts seed x := by
  induction n generalizing x with
  | zero => exact Reach.init hx
  | succ n ih=>
    rcases (expand_mem _ _ _).mp hx with h|⟨z,hz,f,hf,hxy⟩
    · exact ih x h
    · exact Reach.step (ih z hz) hf hxy

theorem reachable_finite_stage (ts : List Map) (seed : List Nat) (x : Nat)
    (hx : Reach ts seed x) : ∃ n,x∈iterate ts seed n := by
  induction hx with
  | init h => exact ⟨0,h⟩
  | @step x y f h hf he ih =>
    obtain ⟨n,hn⟩:=ih
    exact ⟨n+1,(expand_mem _ _ _).mpr (Or.inr ⟨x,hn,f,hf,he⟩)⟩

def Closed (ts : List Map) (xs : List Nat) : Prop :=
  ∀ x∈xs,∀ f∈ts,∃ y,f x=some y ∧ y∈xs

theorem closed_contains_reachable (ts : List Map) (seed xs : List Nat)
    (hseed : ∀ x∈seed,x∈xs) (hclosed : Closed ts xs) (x : Nat)
    (hx : Reach ts seed x) : x∈xs := by
  induction hx with
  | init h=>exact hseed _ h
  | @step x y f hr hf he ih=>
    obtain ⟨z,hz,hm⟩:=hclosed x ih f hf
    rw [he] at hz
    cases hz
    exact hm

theorem least_closed_stage (ts : List Map) (seed : List Nat) (n : Nat)
    (hseed : ∀ x∈seed,x∈iterate ts seed n)
    (hclosed : Closed ts (iterate ts seed n)) :
    ∀ x,x∈iterate ts seed n ↔ Reach ts seed x :=
  fun x=>⟨iterate_sound ts seed n x,closed_contains_reachable ts seed _ hseed hclosed x⟩

/-- Actual schedule may select maps using arbitrary external histories;
    only membership in one fixed literal descriptor family is required. -/
def run (fs : List Map) (x : Nat) : Option Nat :=
  match fs with
  | []=>some x
  | f::rest=>do run rest (← f x)

theorem schedule_closed (ts : List Map) (xs : List Nat) (hclosed : Closed ts xs)
    (fs : List Map) (hfs : ∀ f∈fs,f∈ts) (x : Nat) (hx : x∈xs) :
    ∃ y,run fs x=some y ∧ y∈xs := by
  induction fs generalizing x with
  | nil=>exact ⟨x,rfl,hx⟩
  | cons f fs ih=>
    obtain ⟨z,hz,hm⟩:=hclosed x hx f (hfs f (by simp))
    obtain ⟨y,hy,hym⟩:=ih (fun t ht=>hfs t (by simp [ht])) z hm
    exact ⟨y,by simp [run,hz,hy],hym⟩

/-- Reset-to-list family has a common reachable set equal to seed ∪ targets,
    despite arbitrary schedule length. -/
def resetMaps (targets : List Nat) : List Map :=
  targets.map (fun y=>fun _=>some y)

theorem reset_closed (seed targets : List Nat) :
    Closed (resetMaps targets) (seed++targets) := by
  intro x hx f hf
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hf
  exact ⟨y,rfl,by simp [hy]⟩

theorem reach_mono (ts us : List Map) (seed : List Nat)
    (hsub : ∀ f∈ts,f∈us) {x} (hx : Reach ts seed x) : Reach us seed x := by
  induction hx with
  | init h=>exact Reach.init h
  | step h hf he ih=>exact Reach.step ih (hsub _ hf) he

def bitMaps (n : Nat) : List Map :=
  (List.range n).map (fun i=>fun x=>some (2^i ||| x))

/-- Every n-bit output occurs over the common transition family although
    each individual fixed history has one exact output. -/
theorem common_all_bits (n x : Nat) (hx : x<2^n) : Reach (bitMaps n) [0] x := by
  induction n generalizing x with
  | zero =>
    have he : x=0 := by omega
    subst x
    exact Reach.init (by simp)
  | succ n ih =>
    have inc : ∀ f∈bitMaps n,f∈bitMaps (n+1) := by
      intro f hf
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hf
      have hi' := List.mem_range.mp hi
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩
    by_cases h:x<2^n
    · exact reach_mono _ _ _ inc (ih x h)
    · let y:=x-2^n
      have hy:y<2^n := by rw [Nat.pow_succ] at hx; dsimp [y]; omega
      have hr := reach_mono _ _ _ inc (ih y hy)
      have hf : (fun z=>some (2^n ||| z))∈bitMaps (n+1) :=
        List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩
      apply Reach.step hr hf
      have he : 2^n ||| y = x := by
        have hp:=Nat.two_pow_add_eq_or_of_lt hy 1
        rw [Nat.mul_one] at hp
        rw [←hp]
        dsimp [y]
        omega
      simp [he]

theorem reset_unit_reachable (n i : Nat) (hi : i<n) :
    Reach (resetMaps ((List.range n).map (fun j=>2^j))) [0] (2^i) := by
  apply Reach.step (x:=0) (f:=fun _=>some (2^i)) (Reach.init (by simp))
  · apply List.mem_map.mpr
    exact ⟨2^i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,rfl⟩
  · rfl

#print axioms expand_mem
#print axioms iterate_sound
#print axioms reachable_finite_stage
#print axioms closed_contains_reachable
#print axioms least_closed_stage
#print axioms schedule_closed
#print axioms reset_closed
#print axioms reach_mono
#print axioms common_all_bits
#print axioms reset_unit_reachable
end A3118
