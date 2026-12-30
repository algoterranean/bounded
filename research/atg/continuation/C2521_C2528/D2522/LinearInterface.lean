import Std
namespace LinearInterface
abbrev V (d : Nat) := Fin d → Bool
def add {d : Nat} (x y : V d) : V d := fun i => x i ^^ y i
theorem split_eq {d : Nat} (x y x' y' : V d)
    (h : add x y = add x' y') : add x x' = add y y' := by
  funext i
  have hi := congrFun h i
  simp only [add] at hi ⊢
  cases hx : x i <;> cases hy : y i <;> cases hx' : x' i <;> cases hy' : y' i <;> simp_all
theorem solve_left {d : Nat} (x y : V d) : add (add x y) y = x := by
  funext i
  simp only [add]
  cases x i <;> cases y i <;> rfl
theorem solve_right {d : Nat} (x y : V d) : add (add x y) x = y := by
  funext i
  simp only [add]
  cases x i <;> cases y i <;> rfl

def Sum {d : Nat} (A B : V d → Prop) (z : V d) :=
  ∃ x y, A x ∧ B y ∧ add x y = z

/-- Parent boundary vector can be split into child boundary vectors.
    No dimension or complexity hypothesis needed for this identity. -/
theorem parent_interface {d : Nat} (A B O : V d → Prop) (z : V d)
    (h : Sum A B z) (hz : O z) :
    Sum (fun x => A x ∧ Sum O B x) (fun y => B y ∧ Sum O A y) z := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  exact ⟨x,y,⟨hx,⟨add x y,y,hz,hy,solve_left x y⟩⟩,
    ⟨hy,⟨add x y,x,hz,hx,solve_right x y⟩⟩,rfl⟩

theorem xor_cancel_bridge (a b c e : Bool) (h : (a ^^ c) = (b ^^ e)) :
    (a ^^ b) = (c ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases e <;> simp_all

/-- Local linear functionals agreeing on intersection have decomposition-
    independent glue value on sum. Membership and linearity are explicit. -/
theorem glue_value {d : Nat} (A B : V d → Prop)
    (a b : V d → Bool)
    (ca : ∀ x y,A x→A y→A (add x y))
    (cb : ∀ x y,B x→B y→B (add x y))
    (la : ∀ x y,A x→A y→a (add x y) = (a x ^^ a y))
    (lb : ∀ x y,B x→B y→b (add x y) = (b x ^^ b y))
    (agree : ∀ x,A x→B x→a x=b x)
    (x y x' y' : V d) (hx:A x) (hy:B y) (hx':A x') (hy':B y')
    (h : add x y = add x' y') :
    (a x ^^ b y) = (a x' ^^ b y') := by
  have he := split_eq x y x' y' h
  have h1 := agree (add x x') (ca x x' hx hx') (he ▸ cb y y' hy hy')
  rw [la x x' hx hx',he,lb y y' hy hy'] at h1
  exact xor_cancel_bridge _ _ _ _ h1

/-- Positive sum of products contains a positive product, hence compatible
    selected child states have positive counts (certificate backtracking). -/
theorem positive_sum_pair (l : List (Nat × Nat))
    (h : 0 < (l.map fun x => x.1*x.2).sum) :
    ∃ ab ∈ l, 0<ab.1 ∧ 0<ab.2 := by
  induction l with
  | nil => simp at h
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons] at h
    by_cases hp : 0 < p.1*p.2
    · exact ⟨p,by simp,Nat.pos_of_ne_zero (fun z=>by simp [z] at hp),
        Nat.pos_of_ne_zero (fun z=>by simp [z] at hp)⟩
    · have hz : p.1*p.2=0 := by omega
      have hs : 0 < (List.map (fun x : Nat × Nat => x.1*x.2) ps).sum := by omega
      obtain ⟨ab,hab,hpositive⟩:=ih hs
      exact ⟨ab,by simp [hab],hpositive⟩
#print axioms split_eq
#print axioms parent_interface
#print axioms glue_value
#print axioms positive_sum_pair
end LinearInterface
