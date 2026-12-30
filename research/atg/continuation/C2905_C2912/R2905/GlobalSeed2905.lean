import Std
namespace R2905
-- Local Boolean algebra of the two-copy global XOR proof.
theorem xor_equal (a b y a' b' : Bool)
    (h : (a != b) = y) (h' : (a' != b') = y) (hh : b = b') : a = a' := by
  subst b'
  cases a <;> cases a' <;> cases b <;> cases y <;> simp_all

theorem selector_zero (a a' q b : Bool) (ha : a = a')
    (h : q = true → a = b) (h' : q = true → a' = !b) : q = false := by
  cases q <;> cases b <;> simp_all

theorem or_chain_zero (q t : Bool) (hq : q = false) (ht : t = false) :
    q || t = false := by simp [hq,ht]

-- Global sound side-refutation interface: for each public y,s and
-- coordinate, a proof excludes one value.  The proof source itself
-- is supplied by R2889's explicit PC interpolation algorithm.
variable {X Y S : Type} {n : Nat}
def Projection := Fin n → Bool

variable (A : X → Y → S → Prop) (p : X → Projection (n:=n))
variable (bad : Y → S → Fin n → Bool)

def recover (y : Y) (s : S) : Projection (n:=n) := fun i => !(bad y s i)

theorem recover_exact
    (sound : ∀ x y s i, A x y s → p x i ≠ bad y s i)
    {x : X} {y : Y} {s : S} (h : A x y s) :
    recover bad y s = p x := by
  funext i
  have hi := sound x y s i h
  unfold recover
  cases hb : bad y s i <;> cases hp : p x i <;> simp_all

theorem projection_functional
    (sound : ∀ x y s i, A x y s → p x i ≠ bad y s i)
    {x x' : X} {y : Y} {s : S} (h : A x y s) (h' : A x' y s) :
    p x = p x' := by
  rw [← recover_exact A p bad sound h, ← recover_exact A p bad sound h']

-- No bound on the number of actual preimages. A completion map
-- takes only public image and recovered projection.
variable (f : X → Y) (complete : Y → Projection (n:=n) → X)

theorem candidate_inverse
    (sound : ∀ x y s i, A x y s → p x i ≠ bad y s i)
    (ok : ∀ x y s, A x y s → f (complete y (p x)) = y)
    {x : X} {y : Y} {s : S} (h : A x y s) :
    f (complete y (recover bad y s)) = y := by
  rw [recover_exact A p bad sound h]
  exact ok x y s h

theorem menu_complete
    (sound : ∀ x y s i, A x y s → p x i ≠ bad y s i)
    (ok : ∀ x y s, A x y s → f (complete y (p x)) = y)
    (seeds : List S)
    (total : ∀ x, ∃ s ∈ seeds, A x (f x) s)
    (x : X) :
    ∃ z ∈ seeds.map (fun s => complete (f x) (recover bad (f x) s)), f z = f x := by
  obtain ⟨s,hs,h⟩ := total x
  refine ⟨_, List.mem_map.mpr ⟨s,hs,rfl⟩, ?_⟩
  exact candidate_inverse A p bad f complete sound ok h

theorem menu_length (seeds : List S) (y : Y) :
    (seeds.map (fun s => complete y (recover bad y s))).length = seeds.length := by simp

#print axioms xor_equal
#print axioms selector_zero
#print axioms or_chain_zero
#print axioms recover_exact
#print axioms projection_functional
#print axioms candidate_inverse
#print axioms menu_complete
#print axioms menu_length
end R2905
