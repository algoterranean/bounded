import Std
namespace Root1823

-- A finite observation tree counts possible coverage keys independently
-- of cache schedule. The relation that it covers actual runs is external.
inductive Tree (K : Type)
  | leaf
  | node (key : K) (children : List (Tree K))

def keys {K : Type} : Tree K → List K
  | .leaf => []
  | .node k ts => k :: ts.flatMap keys

theorem root_key {K : Type} (k : K) (ts : List (Tree K)) :
    k ∈ keys (.node k ts) := by simp [keys]

theorem child_keys {K : Type} (k x : K) (ts : List (Tree K))
    (t : Tree K) (h : t ∈ ts) (hx : x ∈ keys t) :
    x ∈ keys (.node k ts) := by
  simp only [keys,List.mem_cons]
  exact Or.inr (List.mem_flatMap.mpr ⟨t,h,hx⟩)

theorem decoder_cover {S R : Type} (states : List S) (dec : S → R)
    (s : S) (r : R) (hs : s ∈ states) (hr : dec s = r) :
    r ∈ states.map dec := by
  exact List.mem_map.mpr ⟨s,hs,hr⟩

theorem decoder_count {S R : Type} (states : List S) (dec : S → R) :
    (states.map dec).length = states.length := by simp

theorem branches_bound (n B r : Nat) (h : n ≤ B) :
    n^r ≤ B^r := Nat.pow_le_pow_left h _

#print axioms root_key
#print axioms child_keys
#print axioms decoder_cover
#print axioms decoder_count
#print axioms branches_bound
end Root1823
