import Std
set_option linter.constructorNameAsVariable false
namespace D2394

abbrev Gate3 (x l y : Bool) : Prop :=
  (!x || y)=true ∧ (!l || y)=true ∧ (x || l || !y)=true

theorem gate_or (x l y : Bool) : Gate3 x l y ↔ y=(x || l) := by
  cases x <;> cases l <;> cases y <;> decide

abbrev NAE (a b c : Bool) : Prop := ¬(a=b ∧ b=c)

theorem or_to_nae_forward (x y z : Bool) :
    (x || y || z)=true → NAE x y (!x && !y) ∧ NAE (!(!x && !y)) z false := by
  cases x <;> cases y <;> cases z <;> decide

theorem or_to_nae_reverse (x y z u : Bool) :
    NAE x y u ∧ NAE (!u) z false → (x || y || z)=true := by
  cases x <;> cases y <;> cases z <;> cases u <;> decide

inductive Color where
  | t | f | b
  deriving DecidableEq, Repr
open Color

def col (x : Bool) : Color := if x then t else f

abbrev Triangle (x y z : Bool) (a b c : Color) : Prop :=
  a≠b ∧ b≠c ∧ a≠c ∧ a≠col x ∧ b≠col y ∧ c≠col z

def paint (x y z : Bool) : Color × Color × Color :=
  match x,y,z with
  | false,false,true => (t,b,f)
  | false,true,false => (t,f,b)
  | false,true,true => (t,f,b)
  | true,false,false => (f,t,b)
  | true,false,true => (f,t,b)
  | true,true,false => (f,b,t)
  | _,_,_ => (b,b,b)

theorem triangle_forward (x y z : Bool) :
    NAE x y z → Triangle x y z (paint x y z).1 (paint x y z).2.1 (paint x y z).2.2 := by
  cases x <;> cases y <;> cases z <;> decide

theorem triangle_reverse (x y z : Bool) (a b c : Color) :
    Triangle x y z a b c → NAE x y z := by
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> decide

-- Positive/negative literal pair has opposite Boolean colors, not B.
theorem pair_colors (a b : Color) : a≠Color.b ∧ b≠Color.b ∧ a≠b →
    (a=col true ∧ b=col false) ∨ (a=col false ∧ b=col true) := by
  cases a <;> cases b <;> decide

-- Bounded prefix witnesses are formed by existential lookup, not iterative
-- running OR or a supplied truth selector; "cover" is nearest-sign adjacency.
theorem prefix_or {start prev j : Nat} (Lit TrueAt : Nat → Prop)
    (hp : prev<j)
    (hcover : ∀ k,start<k→k<j→Lit k→k≤prev)
    (hj : start<j) (hLit : Lit j) :
    (∃ k,start<k ∧ k≤j ∧ Lit k ∧ TrueAt k) ↔
    (∃ k,start<k ∧ k≤prev ∧ Lit k ∧ TrueAt k) ∨ TrueAt j := by
  constructor
  · rintro ⟨k,hk,hkj,hl,ht⟩
    by_cases he:k=j
    · exact Or.inr (he ▸ ht)
    · exact Or.inl ⟨k,hk,hcover k hk (by omega) hl,hl,ht⟩
  · intro h
    rcases h with h|h
    · obtain ⟨k,hk,hle,hl,ht⟩:=h
      exact ⟨k,hk,by omega,hl,ht⟩
    · exact ⟨j,hj,by omega,hLit,h⟩

theorem clause_prefix_sound (start last : Nat) (Live : Nat→Prop)
    (prev : Nat→Nat) (p l : Nat→Bool)
    (hspan : start≤last)
    (hfirst : p start=false) (hlast : p last=true)
    (hlive : last=start ∨ Live last)
    (hprev : ∀ j,start<j→j≤last→Live j→
      start≤prev j ∧ prev j<j ∧ (prev j=start ∨ Live (prev j)))
    (hgate : ∀ j,start<j→j≤last→Live j→p j=(p (prev j) || l j)) :
    ∃ j,start<j ∧ j≤last ∧ Live j ∧ l j=true := by
  classical
  by_cases h : ∃ j,start<j ∧ j≤last ∧ Live j ∧ l j=true
  · exact h
  · apply False.elim
    have hf j (ha : start<j) (hb : j≤last) (hc : Live j) : l j=false := by
      cases he:l j
      · rfl
      · exact False.elim (h ⟨j,ha,hb,hc,he⟩)
    have inv (j : Nat) : start≤j→j≤last→(j=start∨Live j)→p j=false := by
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hsj hjl hl
        rcases hl with hl|hl
        · simpa [hl] using hfirst
        · by_cases he:j=start
          · simpa [he] using hfirst
          · have hsj' : start<j := by omega
            obtain ⟨ha,hb,hc⟩:=hprev j hsj' hjl hl
            rw [hgate j hsj' hjl hl,ih (prev j) hb ha (by omega) hc,hf j hsj' hjl hl]
            rfl
    have hi:=inv last hspan (by omega) hlive
    rw [hlast] at hi
    contradiction

-- Witness transport alone identifies represented existential facts.
theorem witness_transfer {W V : Type} (Sat : W→Prop) (Colorable : V→Prop)
    (f : W→V) (g : V→W)
    (hf : ∀ w,Sat w→Colorable (f w))
    (hg : ∀ v,Colorable v→Sat (g v)) :
    (∃ w,Sat w)↔∃ v,Colorable v :=
  ⟨fun ⟨w,h⟩=>⟨f w,hf w h⟩,fun ⟨v,h⟩=>⟨g v,hg v h⟩⟩

#print axioms gate_or
#print axioms or_to_nae_forward
#print axioms or_to_nae_reverse
#print axioms triangle_forward
#print axioms triangle_reverse
#print axioms pair_colors
#print axioms prefix_or
#print axioms clause_prefix_sound
#print axioms witness_transfer
end D2394
