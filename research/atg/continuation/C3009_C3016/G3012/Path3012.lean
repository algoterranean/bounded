import Std
namespace RootColor3012

def Proper (G : Nat→Nat→Prop) (c : Nat→Bool) : Prop :=
  ∀ a b, G a b → c a ≠ c b

inductive Path (G : Nat→Nat→Prop) : Nat → Nat → Prop
| nil (v) : Path G v v
| snoc {v a b} : Path G v a → G a b → Path G v b

theorem stable_on_path {G : Nat→Nat→Prop} {v w : Nat}
    (p : Path G v w) {c d : Nat→Bool}
    (hc : Proper G c) (hd : Proper G d) (he : c v=d v) :
    c w=d w := by
  induction p with
  | nil => exact he
  | @snoc b j p edge ih =>
    have hh := hc b j edge
    have hk := hd b j edge
    cases h: c b <;> cases h':c j <;> cases h'':d j <;> simp_all

theorem anchor_injective {G : Nat→Nat→Prop} {root : Nat}
    (conn : ∀ v, Path G root v) {c d : Nat→Bool}
    (hc : Proper G c) (hd : Proper G d) (he : c root=d root) :
    c=d := by
  funext v
  exact stable_on_path (conn v) hc hd he

theorem three_not_distinct {G : Nat→Nat→Prop} {root : Nat}
    (conn : ∀ v, Path G root v) {a b c : Nat→Bool}
    (ha : Proper G a) (hb : Proper G b) (hc : Proper G c):
    a=b ∨ a=c ∨ b=c := by
  by_cases h : a root=b root
  · exact Or.inl (anchor_injective conn ha hb h)
  · by_cases h' : a root=c root
    · exact Or.inr (Or.inl (anchor_injective conn ha hc h'))
    · have hh : b root=c root := by cases aa:a root <;> cases bb:b root <;> cases cc:c root <;> simp_all
      exact Or.inr (Or.inr (anchor_injective conn hb hc hh))

theorem four_names_distinct {N x : Nat} (hN : N % 2 = 1)
    (hx : 1 < x) (hb : x < N-1) :
    1 ≠ N-1 ∧ 1 ≠ x ∧ 1 ≠ N-x ∧
    N-1 ≠ x ∧ N-1 ≠ N-x ∧ x ≠ N-x := by omega

#print axioms four_names_distinct
#print axioms stable_on_path
#print axioms anchor_injective
#print axioms three_not_distinct
end RootColor3012
