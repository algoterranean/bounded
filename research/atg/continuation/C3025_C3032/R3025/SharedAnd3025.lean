import Std
namespace R3025
-- Private variable scope; projected parameters already substituted.
def Agree (scope : Nat→Prop) (x y : Nat→Bool) :=
  ∀ i,scope i→x i=y i

def Local (scope : Nat→Prop) (V : (Nat→Bool)→Prop) :=
  ∀ x y,Agree scope x y→(V x↔V y)

def merge (L : Nat→Bool) (x y : Nat→Bool) : Nat→Bool :=
  fun i=>if L i then x i else y i

theorem merge_disjoint
    (L R : Nat→Bool)
    (disj : ∀ i,L i=true→R i=false)
    (V W : (Nat→Bool)→Prop)
    (hV : Local (fun i=>L i=true) V)
    (hW : Local (fun i=>R i=true) W)
    (x y : Nat→Bool) (hx : V x) (hy : W y) :
    V (merge L x y) ∧ W (merge L x y) := by
  constructor
  · apply (hV x _ ?_).mp hx
    intro i hi; simp [merge,hi]
  · apply (hW y _ ?_).mp hy
    intro i hi
    have h : L i=false := by
      cases he : L i
      · rfl
      · have hn := disj i he
        simp [hi] at hn
    simp [merge,h]

def Has (V : (Nat→Bool)→Prop) := ∃x,V x

theorem and_exact (L R : Nat→Bool)
    (disj : ∀ i,L i=true→R i=false)
    (V W : (Nat→Bool)→Prop)
    (hV : Local (fun i=>L i=true) V)
    (hW : Local (fun i=>R i=true) W) :
    Has (fun x=>V x ∧ W x) ↔ Has V ∧ Has W := by
  constructor
  · rintro ⟨x,hx,hy⟩; exact ⟨⟨x,hx⟩,⟨x,hy⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨merge L x y,merge_disjoint L R disj V W hV hW x y hx hy⟩

theorem or_exact (V : (Nat→Bool)→Prop) (C : List ((Nat→Bool)→Prop))
    (cover : ∀ w,V w→∃ B∈C,B w) :
    Has V ↔ ∃ B∈C,Has (fun w=>V w∧B w) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨B,hB,hBw⟩ := cover w hw
    exact ⟨B,hB,w,hw,hBw⟩
  · rintro ⟨B,hB,w,hw,hBw⟩; exact ⟨w,hw⟩

#print axioms merge_disjoint
#print axioms and_exact
#print axioms or_exact
end R3025
