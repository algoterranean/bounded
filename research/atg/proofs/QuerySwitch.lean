import Std
/-! A finite query adversary for a two-live-path subfamily of full layered
  permutations: each layer is either the identity or a transposition. The
  actual BIP switching argument, residual restrictions and circuit-to-tree
  reduction are not formalized here. -/
namespace ATGQuerySwitch

inductive Tree where
  | leaf : Bool → Tree
  | ask : Nat → Tree → Tree → Tree
  deriving Repr

def height : Tree → Nat
  | .leaf _ => 0
  | .ask _ t f => 1 + max (height t) (height f)

def run : Tree → (Nat → Bool) → Bool
  | .leaf b, _ => b
  | .ask i t f, x => if x i then run t x else run f x

def queried : Tree → (Nat → Bool) → List Nat
  | .leaf _, _ => []
  | .ask i t f, x => i :: (if x i then queried t x else queried f x)

theorem queriedLength (t : Tree) (x : Nat → Bool) :
    (queried t x).length ≤ height t := by
  induction t with
  | leaf b => simp [queried,height]
  | ask i t f it iff =>
    cases h : x i with
    | false =>
      simp [height,queried,h]
      omega
    | true =>
      simp [height,queried,h]
      omega

-- If a single bit does not lie on the actual adaptive path, even later
-- queries cannot change after flipping that bit.
def toggle (x : Nat → Bool) (j i : Nat) : Bool :=
  if i = j then !x i else x i

theorem unqueriedInvariant (t : Tree) (x : Nat → Bool) (j : Nat)
    (h : j ∉ queried t x) : run t (toggle x j) = run t x := by
  induction t with
  | leaf b => simp [run]
  | ask i t f it iff =>
    have hj : i ≠ j := by
      intro eq
      apply h
      simp [queried,eq]
    have hq : toggle x j i = x i := by simp [toggle,hj]
    cases hi : x i with
    | false =>
      have hsub : j ∉ queried f x := by
        intro hm
        apply h
        simp [queried,hi,hm]
      simp [run,hq,hi,iff hsub]
    | true =>
      have hsub : j ∉ queried t x := by
        intro hm
        apply h
        simp [queried,hi,hm]
      simp [run,hq,hi,it hsub]

theorem coveredLength (k : Nat) (qs : List Nat)
    (h : ∀ i, i < k → i ∈ qs) : k ≤ qs.length := by
  induction k generalizing qs with
  | zero => omega
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self k)
    have hsmall : ∀ i, i < k → i ∈ qs.erase k := by
      intro i hi
      apply (List.mem_erase_of_ne (Nat.ne_of_lt hi)).2
      exact h i (Nat.lt_succ_of_lt hi)
    have hlen := ih (qs.erase k) hsmall
    rw [List.length_erase_of_mem hk] at hlen
    have hp : 0 < qs.length := List.length_pos_of_mem hk
    omega

theorem missingLayer (t : Tree) (x : Nat → Bool) (k : Nat)
    (h : height t < k) : ∃ j, j < k ∧ j ∉ queried t x := by
  apply Classical.byContradiction
  intro nn
  have cover : ∀ i, i < k → i ∈ queried t x := by
    intro i hi
    apply Classical.byContradiction
    intro hm
    exact nn ⟨i,hi,hm⟩
  have a := coveredLength k (queried t x) cover
  have b := queriedLength t x
  omega

-- Two live paths are labelled false/true. A matching at layer i is
-- identity when x i = false and the transposition when x i = true.
-- Starting on path false, the endpoint label after k matchings is:
def endpoint (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | k+1 => Bool.xor (endpoint x k) (x k)

def allIdentity : Nat → Bool := fun _ => false

theorem identityEndpoint (k : Nat) : endpoint allIdentity k = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [endpoint,allIdentity,ih]

theorem beforeSwitchEndpoint (k j : Nat) (hj : k ≤ j) :
    endpoint (toggle allIdentity j) k = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hj' : k ≤ j := by omega
    have hn : k ≠ j := by omega
    simp [endpoint,toggle,allIdentity,hn,ih hj']

theorem singleSwitchEndpoint (k j : Nat) (hj : j < k) :
    endpoint (toggle allIdentity j) k = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases eq : k = j
    · subst j
      have before := beforeSwitchEndpoint k k (Nat.le_refl k)
      simp [endpoint,toggle,allIdentity,before]
    · have hj' : j < k := by omega
      simp [endpoint,toggle,allIdentity,eq,ih hj']

-- Vertex-direction querying on either live path at a matching layer
-- reveals at most that layer's swap bit. Thus a short tree for PMM on
-- this two-path subfamily would give a forbidden Boolean query tree.
theorem noShallowEndpointTree (t : Tree) (k : Nat)
    (h : height t < k)
    (correct : ∀ x : Nat → Bool, run t x = !(endpoint x k)) : False := by
  obtain ⟨j,hj,hm⟩ := missingLayer t allIdentity k h
  have same := unqueriedInvariant t allIdentity j hm
  rw [correct (toggle allIdentity j), correct allIdentity] at same
  simp [singleSwitchEndpoint k j hj,identityEndpoint k] at same

-- A depth-indexed matching-query tree can make a predecessor or successor
-- query at any layer and vertex. The two-path switch family acts as identity
-- on every vertex numbered >=2, and the transposition is self-inverse.
-- Allowing arbitrary Nat-valued branches is conservative for any finite width.
inductive MatchTree : Nat → Type where
  | leaf (d : Nat) (b : Bool) : MatchTree d
  | ask {d : Nat} (layer vertex : Nat) (backwards : Bool)
        (children : Nat → MatchTree d) : MatchTree (d+1)

def switchedVertex (vertex : Nat) : Nat :=
  if vertex = 0 then 1 else if vertex = 1 then 0 else vertex

def matchAnswer (x : Nat → Bool) (layer vertex : Nat) (_backwards : Bool) : Nat :=
  if x layer then switchedVertex vertex else vertex

def matchRun {d : Nat} (t : MatchTree d) (x : Nat → Bool) : Bool :=
  match t with
  | .leaf _ b => b
  | .ask layer vertex backwards children =>
    matchRun (children (matchAnswer x layer vertex backwards)) x

def restrictSwitch {d : Nat} (t : MatchTree d) : Tree :=
  match t with
  | .leaf _ b => .leaf b
  | .ask layer vertex _ children =>
    if vertex < 2 then
      .ask layer (restrictSwitch (children (switchedVertex vertex)))
        (restrictSwitch (children vertex))
    else restrictSwitch (children vertex)

theorem switchRestrictionHeight {d : Nat} (t : MatchTree d) :
    height (restrictSwitch t) ≤ d := by
  induction t with
  | leaf d b => simp [restrictSwitch,height]
  | @ask d layer vertex backward child ih =>
    by_cases h : vertex < 2
    · have h1 := ih (switchedVertex vertex)
      have h2 := ih vertex
      simp [restrictSwitch,height,h]
      omega
    · have h1 := ih vertex
      simp [restrictSwitch,h]
      omega

theorem switchRestrictionExact {d : Nat} (t : MatchTree d) (x : Nat → Bool) :
    run (restrictSwitch t) x = matchRun t x := by
  induction t with
  | leaf d b => rfl
  | @ask d layer vertex backwards child ih =>
    by_cases h : vertex < 2
    · cases hx : x layer <;> simp [restrictSwitch,h,run,hx,matchRun,matchAnswer,ih]
    · have e : switchedVertex vertex = vertex := by
        have h0 : vertex ≠ 0 := by omega
        have h1 : vertex ≠ 1 := by omega
        simp [switchedVertex,h0,h1]
      cases hx : x layer <;> simp [restrictSwitch,h,matchRun,matchAnswer,hx,e,ih]

theorem noShallowMatchingTree {d : Nat} (t : MatchTree d) (k : Nat)
    (h : d < k)
    (correct : ∀ x : Nat → Bool, matchRun t x = !(endpoint x k)) : False := by
  have hheight : height (restrictSwitch t) < k :=
    Nat.lt_of_le_of_lt (switchRestrictionHeight t) h
  exact noShallowEndpointTree (restrictSwitch t) k hheight
    (fun x => (switchRestrictionExact t x).trans (correct x))

#print axioms queriedLength
#print axioms unqueriedInvariant
#print axioms coveredLength
#print axioms missingLayer
#print axioms noShallowEndpointTree
#print axioms switchRestrictionHeight
#print axioms switchRestrictionExact
#print axioms noShallowMatchingTree
end ATGQuerySwitch
