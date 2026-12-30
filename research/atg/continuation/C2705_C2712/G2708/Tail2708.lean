import ParityCarry2708
namespace ATG.G2708

theorem ones_append (xs ys:List Bool) : ones (xs++ys)=ones xs+ones ys := by
  induction xs with
  | nil=>simp [ones]
  | cons a as ih=>simp [ones,ih,Nat.add_assoc]

theorem one_member (xs:List Bool) (h:true∈xs) : 1≤ones xs := by
  induction xs with
  | nil=>simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl|he
    · simp [ones]
    · have h:=ih he
      simp only [ones]
      omega

theorem nonzero_has_one (x w:Nat) (hx:0<x) (hw:x<2^w) :
    ∃ i,i<w ∧ x.testBit i=true := by
  by_cases he:∃ i,i<w ∧ x.testBit i=true
  · exact he
  · exfalso
    have h0:x=0:=by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.zero_testBit]
      by_cases hi:i<w
      · cases hb:x.testBit i
        · rfl
        · exact False.elim (he ⟨i,hi,hb⟩)
      · apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))
    omega

def field (w x:Nat):List Bool:=List.ofFn (fun i:Fin w=>x.testBit i)

theorem positive_field (w x:Nat) (hx:0<x) (hw:x<2^w) : 1≤ones (field w x) := by
  obtain ⟨i,hi,hb⟩:=nonzero_has_one x w hx hw
  apply one_member
  exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,hb⟩

def doubledTail (w:Nat) (xs:List Nat):List Bool :=
  xs.flatMap (fun x=>field w x++field w x)

theorem doubled_ones (w:Nat) (xs:List Nat)
    (h:∀ x∈xs,0<x ∧ x<2^w) : 2*xs.length≤ones (doubledTail w xs) := by
  induction xs with
  | nil=>simp [doubledTail,ones]
  | cons a as ih =>
    have ha:=h a (by simp)
    have ho:=positive_field w a ha.1 ha.2
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [doubledTail,List.flatMap_cons,ones_append,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

/-- The actual D2634 duplicate-parent field layout supplies xs of length
G-h, with all parent values positive and paid width w. The arbitrary
irregular low prefix contributes only extra nonnegative ones. -/
theorem actual_tail_flips (w:Nat) (xs:List Nat) (pre:List Bool)
    (h:∀ x∈xs,0<x ∧ x<2^w) :
    2*xs.length≤changesFrom (scan (pre++doubledTail w xs)) false := by
  rw [flips_exact,ones_append]
  have ht:=doubled_ones w xs h
  omega

#print axioms ones_append
#print axioms one_member
#print axioms nonzero_has_one
#print axioms positive_field
#print axioms doubled_ones
#print axioms actual_tail_flips
end ATG.G2708
