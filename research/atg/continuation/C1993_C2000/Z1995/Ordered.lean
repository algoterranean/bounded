import Std
namespace Z1995

/-- An operand determined by root cannot split a projected root across
    two current children, even before future innovations are solved. -/
theorem projected_split_disjoint {A R : Type}
    (p : A → R) (Cell : A → Prop) (b : A → Bool)
    (fiber : ∀ a c, Cell a → Cell c → p a=p c → b a=b c) :
    ¬ ∃ a c, Cell a ∧ Cell c ∧ b a=false ∧ b c=true ∧ p a=p c := by
  rintro ⟨a,c,ha,hc,h0,h1,hp⟩
  have h := fiber a c ha hc hp
  rw [h0,h1] at h
  contradiction

theorem projected_split_cover {A R : Type}
    (p : A → R) (Cell : A → Prop) (b : A → Bool) (r : R)
    (h : ∃ a, Cell a ∧ p a=r) :
    (∃ a, Cell a ∧ p a=r ∧ b a=false) ∨
    (∃ a, Cell a ∧ p a=r ∧ b a=true) := by
  obtain ⟨a,ha,hp⟩ := h
  cases hb : b a with
  | false => exact Or.inl ⟨a,ha,hp,hb⟩
  | true => exact Or.inr ⟨a,ha,hp,hb⟩

theorem shrink_minimum {A : Type} (C D : A → Prop) (idx : A → Nat)
    (sub : ∀ a, D a → C a) (c d : A)
    (hmin : ∀ a, C a → idx c ≤ idx a) (hd : D d) :
    idx c ≤ idx d := hmin d (sub d hd)

theorem priority_least {A : Type} (Val : A → Prop) (idx : A → Nat)
    (a : A) (ha : Val a)
    (coverage : ∀ b, Val b → idx a ≤ idx b) :
    Val a ∧ ∀ b, Val b → idx a ≤ idx b := ⟨ha,coverage⟩

theorem early_no {A : Type} (Val : A → Prop) (idx : A → Nat)
    (L : Nat) (h : ∀ a, Val a → L ≤ idx a) :
    ¬ ∃ a, Val a ∧ idx a < L := by
  rintro ⟨a,ha,hl⟩
  exact (Nat.not_lt_of_ge (h a ha)) hl

theorem root_depth (n d r : Nat) (h : r+d ≤ n) : d ≤ n :=
  Nat.le_trans (Nat.le_add_left d r) h

theorem depth_min_pair_injective {A : Type} (depth m : A → Nat)
    (h : ∀ a b, depth a=depth b → m a=m b → a=b)
    (a b : A) (hab : (depth a,m a)=(depth b,m b)) : a=b := by
  exact h a b (congrArg Prod.fst hab) (congrArg Prod.snd hab)

theorem valid_tag {A : Type} (P N : A → Prop)
    (accept : A → Prop) (checked : ∀ a, accept a → P a ∨ N a)
    (a : A) (h : accept a) : P a ∨ N a := checked a h

#print axioms projected_split_disjoint
#print axioms projected_split_cover
#print axioms shrink_minimum
#print axioms priority_least
#print axioms early_no
#print axioms root_depth
#print axioms depth_min_pair_injective
#print axioms valid_tag
end Z1995
