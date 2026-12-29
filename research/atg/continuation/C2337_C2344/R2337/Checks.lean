import Std
namespace R2337

theorem actual_owner_obstruction {P A : Type} (Good : P → A → Prop)
    (ports : List A → Prop) (owner : (l : List A) → P)
    (wins : ∀ l, ports l → ∀ a, a ∈ l → ¬ Good (owner l) a)
    (cover : List A) (fit : ports cover)
    (hits : ∀ l, ports l → ∃ a, a ∈ cover ∧ Good (owner l) a) :
    False := by
  obtain ⟨a,ha,hg⟩ := hits cover fit
  exact wins cover fit a ha hg

theorem no_paid_cover {P A : Type} (Good : P → A → Prop)
    (ports : List A → Prop) (owner : List A → P)
    (wins : ∀ l, ports l → ∀ a, a ∈ l → ¬ Good (owner l) a) :
    ∀ l, ports l → ∃ p, (∃ z, ports z ∧ owner z = p) ∧
      (∀ a, a ∈ l → ¬ Good p a) := by
  intro l hl
  exact ⟨owner l,⟨l,hl,rfl⟩,wins l hl⟩

def charge (w : Nat) : Nat := 2*w+2
def cost : List Nat → Nat
  | [] => 0
  | x::xs => charge x + cost xs

theorem bounded_charge (l : List Nat) (b : Nat)
    (h : ∀ w, w ∈ l → w ≤ b) :
    cost l ≤ l.length * charge b := by
  induction l with
  | nil => simp [cost]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem x hq))
    have hc : charge x ≤ charge b := by unfold charge; omega
    simp only [cost, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem rank_capacity (r b M : Nat) (h : M < r * charge b) :
    M / charge b < r := by
  have pos : 0 < charge b := by unfold charge; omega
  exact (Nat.div_lt_iff_lt_mul pos).2 h

theorem sound_support {P A R : Type} [Zero R]
    (Good : P → A → Prop) (B : P → A → R)
    (sound : ∀ p a, B p a ≠ 0 → Good p a)
    (cover : List A)
    (hit : ∀ p, ∃ a, a ∈ cover ∧ B p a ≠ 0) :
    ∀ p, ∃ a, a ∈ cover ∧ Good p a := by
  intro p
  obtain ⟨a,ha,hb⟩ := hit p
  exact ⟨a,ha,sound p a hb⟩

theorem complete_reduction {F P A W : Type} (Sat : F → W → Prop)
    (Good : P → A → Prop) (R : F → P) (Lift : F → A → W)
    (sound : ∀ f a, Good (R f) a → Sat f (Lift f a))
    (cover : List A)
    (complete : ∀ f, (∃ w,Sat f w) → ∃ a, a ∈ cover ∧ Good (R f) a)
    (f : F) : (∃ w,Sat f w) ↔ ∃ a, a ∈ cover ∧ Good (R f) a := by
  constructor
  · exact complete f
  · intro h
    obtain ⟨a,_,ha⟩ := h
    exact ⟨Lift f a,sound f a ha⟩

theorem weighted_rank_increment (r1 r2 c1 c2 : Nat) (hr : r1 ≤ r2) (hc : c1 ≤ c2) :
    r1*c1+(r2-r1)*c2 ≤ r2*c2 := by
  have h : r1*c1 ≤ r1*c2 := Nat.mul_le_mul_left _ hc
  have he : r2*c2=r1*c2+(r2-r1)*c2 := by
    have e : r2=r1+(r2-r1) := by omega
    calc
      r2*c2 = (r1+(r2-r1))*c2 := congrArg (fun t => t*c2) e
      _ = _ := Nat.add_mul _ _ _
  rw [he];omega

#print axioms actual_owner_obstruction
#print axioms no_paid_cover
#print axioms bounded_charge
#print axioms rank_capacity
#print axioms sound_support
#print axioms complete_reduction
#print axioms weighted_rank_increment
end R2337
