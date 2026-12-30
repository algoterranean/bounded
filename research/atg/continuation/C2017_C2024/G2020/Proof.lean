import Std
namespace G2020
abbrev Lit := Nat × Bool
def Sat (a : Nat → Bool) (C : List Lit) : Prop :=
 ∃ l, l ∈ C ∧ a l.1 = l.2
def resolve (C D : List Lit) (v : Nat) (b : Bool) :=
 C.filter (fun l => l != (v,b)) ++ D.filter (fun l => l != (v,!b))

theorem resolution_sound (a : Nat → Bool) (C D : List Lit) (v : Nat) (b : Bool)
 (hc : Sat a C) (hd : Sat a D) : Sat a (resolve C D v b) := by
 unfold Sat at *
 by_cases h : a v = b
 · obtain ⟨l,hl,he⟩ := hd
   have hn : l ≠ (v,!b) := by
     intro eq
     subst l
     cases b <;> simp_all
   refine ⟨l,?_,he⟩
   apply List.mem_append.mpr
   right
   apply List.mem_filter.mpr
   exact ⟨hl, by simpa using hn⟩
 · obtain ⟨l,hl,he⟩ := hc
   have hn : l ≠ (v,b) := by
     intro eq
     subst l
     exact h he
   refine ⟨l,?_,he⟩
   apply List.mem_append.mpr
   left
   apply List.mem_filter.mpr
   exact ⟨hl, by simpa using hn⟩

theorem weakening_sound (a : Nat → Bool) (C D : List Lit)
 (sub : ∀ l, l∈C → l∈D) (h : Sat a C) : Sat a D := by
 obtain ⟨l,hl,he⟩ := h
 exact ⟨l,sub l hl,he⟩

theorem copy_definition (x c : Bool) :
 ((c = true → x = true) ∧ (x = true → c = true)) ↔ c=x := by
 cases x <;> cases c <;> decide

theorem prefix_definition (prev l z : Bool) :
 ((z=true→prev=true) ∧ (z=true→l=false) ∧
   (prev=true→l=false→z=true)) ↔ z=(prev && !l) := by
 cases prev <;> cases l <;> cases z <;> decide

theorem prefix_falsity (a b z : Bool) (h : z=true → a=true ∧ b=false) :
 z=true → b=false := fun hp => (h hp).2

theorem trans_copy (a b c : Bool)
 (h : a=true→b=true) (k : b=true→c=true) : a=true→c=true :=
 fun p => k (h p)

theorem no_record_transport {W Z : Type} (F : W → Prop) (K : Z → Prop)
 (f : W → Z) (lift : ∀ w, F w→K (f w)) (w : W) (no : ¬K (f w)) :
 ¬F w := fun h => no (lift w h)

theorem yes_record_transport {W Z : Type} (F : W → Prop) (K : Z → Prop)
 (g : Z → W) (lift : ∀ z, K z→F (g z)) (z : Z) (yes : K z) :
 F (g z) := lift z yes

#print axioms resolution_sound
#print axioms weakening_sound
#print axioms copy_definition
#print axioms prefix_definition
#print axioms prefix_falsity
#print axioms trans_copy
#print axioms no_record_transport
#print axioms yes_record_transport
end G2020
