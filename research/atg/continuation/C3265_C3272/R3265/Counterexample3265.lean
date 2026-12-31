import Std
namespace ATG.Counterexample3265
inductive Tree where
| leaf
| node (known : Bool) (left right : Tree)

def spine : Tree → Prop
  | .leaf => True
  | .node b _ r => b = true ∧ spine r

def closed : Tree → Prop
  | .leaf => True
  | .node b l r => closed l ∧ closed r ∧ (b = true → spine l)

def full : Tree → Prop
  | .leaf => True
  | .node b l r => b = true ∧ full l ∧ full r

theorem spine_closed_full (t : Tree) (hs : spine t) (hc : closed t) : full t := by
  induction t with
  | leaf => trivial
  | node b l r ihl ihr =>
    exact ⟨hs.1, ihl (hc.2.2 hs.1) hc.1, ihr hs.2 hc.2.1⟩

def nodes : Tree → Nat
  | .leaf => 0
  | .node _ l r => 1 + nodes l + nodes r

def acquired : Tree → Nat
  | .leaf => 0
  | .node b l r => (if b then 1 else 0) + acquired l + acquired r

theorem full_count (t : Tree) (h : full t) : acquired t = nodes t := by
  induction t with
  | leaf => rfl
  | node b l r ihl ihr =>
    change b=true ∧ full l ∧ full r at h
    simp [acquired, nodes, h.1, ihl h.2.1, ihr h.2.2]

theorem all_spine_requires_all (t : Tree) (hs : spine t) (hc : closed t) :
    acquired t = nodes t :=
  full_count t (spine_closed_full t hs hc)

theorem rise_bound (f : Nat → Nat) (s cap : Nat)
    (h : ∀ i, i < s → f i < f (i+1)) (hc : f s ≤ cap) :
    s + f 0 ≤ cap := by
  have h' : ∀ j, j ≤ s → j+f 0≤f j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have ht := ih (by omega)
      have hf := h j (by omega)
      omega
  exact Nat.le_trans (h' s (Nat.le_refl _)) hc

theorem binary_block_rise (h a b U : Nat) (ha : a<U) :
    h+a < h+U+b := by omega

#print axioms spine_closed_full
#print axioms full_count
#print axioms all_spine_requires_all
#print axioms rise_bound
#print axioms binary_block_rise
end ATG.Counterexample3265
