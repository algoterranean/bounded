import Std
namespace ATG.G2588
abbrev Lit := Nat × Bool
abbrev CNF := List (List Lit)
def Holds (x : Nat → Bool) (c : List Lit) := ∃ l ∈ c, x l.1 = l.2
def Sat (x : Nat → Bool) (g : CNF) := ∀ c ∈ g, Holds x c
def shift (c : List Lit) := c.map fun l => (l.1+1,l.2)
def gate (g : CNF) := g.map fun c => (0,true)::shift c
def pad (v : Nat) := (List.range v).map fun i => [(i+1,true),(i+1,false)]
def liftCNF (g : CNF) (v : Nat) := gate g ++ pad v
def residual (g : CNF) (v : Nat) := liftCNF g v ++ [[(0,false)]]
theorem pad_sat (x : Nat → Bool) (v : Nat) : Sat x (pad v) := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  cases h : x (i+1)
  · exact ⟨(i+1,false),by simp,h⟩
  · exact ⟨(i+1,true),by simp,h⟩
theorem lift_sat (g : CNF) (v : Nat) (x : Nat → Bool) (h : x 0=true) :
    Sat x (liftCNF g v) := by
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨_,_,rfl⟩:=List.mem_map.mp hc
    exact ⟨(0,true),by simp,h⟩
  · exact pad_sat x v c hc
theorem residual_project (g : CNF) (v : Nat) (x : Nat → Bool)
    (h : Sat x (residual g v)) : Sat (fun i => x (i+1)) g := by
  have h0 := h [(0,false)] (by simp [residual])
  have hfalse : x 0=false := by simpa [Holds] using h0
  intro c hc
  have hh := h ((0,true)::shift c) (by simp [residual,liftCNF,gate]; exact Or.inl ⟨c,hc,rfl⟩)
  obtain ⟨l,hl,he⟩:=hh
  rcases List.mem_cons.mp hl with hsel|hrest
  · subst l; simp [hfalse] at he
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hrest
    exact ⟨q,hq,he⟩
theorem residual_lift (g : CNF) (v : Nat) (x : Nat → Bool) (h : Sat x g) :
    Sat (fun i => if i=0 then false else x (i-1)) (residual g v) := by
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
      obtain ⟨l,hl,he⟩:=h q hq
      refine ⟨(l.1+1,l.2),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l,hl,rfl⟩),?_⟩
      simpa using he
    · exact pad_sat _ v c hc
  · simp at hc
    subst c
    exact ⟨(0,false),by simp,by simp⟩
theorem residual_equiv (g : CNF) (v : Nat) :
    (∃ x, Sat x (residual g v)) ↔ ∃ x, Sat x g :=
  ⟨fun ⟨x,h⟩ => ⟨_,residual_project g v x h⟩,
   fun ⟨x,h⟩ => ⟨_,residual_lift g v x h⟩⟩
def miss (found : Bool) (v : Nat) := if found then 0 else 2^v
theorem forced_receipt (found : Bool) (v budget rest : Nat)
    (h : budget < 2^v) (hm : miss found v + rest ≤ budget) : found=true := by
  cases found <;> simp_all [miss] <;> omega
#print axioms lift_sat
#print axioms residual_equiv
#print axioms forced_receipt
end ATG.G2588
namespace ATG.G2588
theorem twoPow_ge (s : Nat) : s ≤ 2^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.pow_succ]
    have hp : 1≤2^s := Nat.one_le_pow _ _ (by decide)
    omega
theorem cube_margin (s a : Nat) (hs : 16≤s) (ha : a≤s) :
    4*s*a < s^3-1 := by
  have h₁ := Nat.mul_le_mul_left (4*s) ha
  have h₂ := Nat.mul_le_mul_left (s*s) hs
  have h₃ : 1≤s*s := Nat.mul_le_mul (show 1≤s by omega) (show 1≤s by omega)
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
  rw [Nat.mul_comm (s*s) 16] at h₂
  have hh : 4*s*s=4*(s*s) := Nat.mul_assoc 4 s s
  rw [hh] at h₁
  omega
theorem budget_margin (s a B : Nat) (hs : 16≤s) (ha : a≤s)
    (hB : B≤8*s^3) : B^a < 2^(s^3-1) := by
  have hpow := Nat.pow_le_pow_left (twoPow_ge s) 3
  have hB' : B ≤ 2^(4*s) := by
    have hh := Nat.mul_le_mul_left 8 hpow
    rw [← Nat.pow_mul] at hh
    change 8*s^3 ≤ 2^3*2^(s*3) at hh
    rw [← Nat.pow_add] at hh
    exact Nat.le_trans hB (Nat.le_trans hh (Nat.pow_le_pow_right (by decide) (by omega)))
  have h1 := Nat.pow_le_pow_left hB' a
  rw [← Nat.pow_mul] at h1
  exact Nat.lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) (cube_margin s a hs ha))
#print axioms budget_margin
end ATG.G2588
