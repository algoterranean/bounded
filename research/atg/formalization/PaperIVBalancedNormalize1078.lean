import PaperIVBalancedSize1078

/-! Exact unsigned comparison and normalized neighbour selection over actual
finite Boolean words. The compare state carries less/equal bits (no oracle
or semantic improving-map predicate). The circuit recurrence reads each
bit once, from most significant to least significant in a little-endian
word, then a shared less-bit controls all the muxes. -/
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint

def bitValue (b : Bool) : Nat := if b then 1 else 0
def unsignedValue : List Bool → Nat
  | [] => 0
  | b::xs => bitValue b + 2*unsignedValue xs

def compareStep (a b : Bool) (state : Bool×Bool) : Bool×Bool :=
  (state.1 || (state.2 && !a && b),state.2 && !(addF a b))

def compareWord : List Bool → List Bool → Bool×Bool
  | [],[] => (false,true)
  | a::xs,b::ys => compareStep a b (compareWord xs ys)
  | _,_ => (false,false)

theorem compare_exact (xs ys : List Bool) (h : xs.length=ys.length) :
    compareWord xs ys=(decide (unsignedValue xs<unsignedValue ys),decide (unsignedValue xs=unsignedValue ys)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have htail : xs.length=ys.length := by simpa using h
      rw [compareWord,ih ys htail]
      cases a <;> cases b <;>
        simp [compareStep,addF,bitValue,unsignedValue] <;> try omega
      all_goals
        constructor
        · apply Bool.eq_iff_iff.mpr
          simp
          omega
        · omega

def mux (select a b : Bool) : Bool := (select && a) || (!select && b)

theorem mux_exact (s a b : Bool) : mux s a b=if s then a else b := by
  cases s <;> simp [mux]

def normalizedWord {n : Nat} (x y : Fin n→Bool) (cx cy : List Bool) : Fin n→Bool :=
  fun i=>mux (compareWord cy cx).1 (y i) (x i)

theorem normalizedWord_exact {n : Nat} (x y : Fin n→Bool) (cx cy : List Bool)
    (h : cx.length=cy.length) :
    normalizedWord x y cx cy=if unsignedValue cy<unsignedValue cx then y else x := by
  funext i
  unfold normalizedWord
  rw [compare_exact cy cx h.symm,mux_exact]
  by_cases ht : unsignedValue cy<unsignedValue cx <;> simp [ht]

theorem normalize_cost_exact {n : Nat} (N : (Fin n→Bool)→Fin n→Bool)
    (C : (Fin n→Bool)→List Bool) (w : Nat) (hlen : ∀ x,(C x).length=w)
    (x : Fin n→Bool) :
    normalizedWord x (N x) (C x) (C (N x))=normalized N (fun z=>unsignedValue (C z)) x := by
  rw [normalizedWord_exact _ _ _ _ (by rw [hlen,hlen])]
  rfl

theorem normalizedWord_fixed_iff {n : Nat} (N : (Fin n→Bool)→Fin n→Bool)
    (C : (Fin n→Bool)→List Bool) (w : Nat) (hlen : ∀ x,(C x).length=w)
    (x : Fin n→Bool) :
    normalizedWord x (N x) (C x) (C (N x))=x ↔ unsignedValue (C x)≤unsignedValue (C (N x)) := by
  rw [normalize_cost_exact N C w hlen]
  exact normalized_fixed_iff _ _ x

theorem normalizedWord_fixed_exists {n : Nat} (N : (Fin n→Bool)→Fin n→Bool)
    (C : (Fin n→Bool)→List Bool) (w : Nat) (hlen : ∀ x,(C x).length=w) :
    ∃ x,normalizedWord x (N x) (C x) (C (N x))=x := by
  obtain ⟨x,hx⟩ := finite_fixed_exists N (fun x=>unsignedValue (C x))
  exact ⟨x,(normalize_cost_exact N C w hlen x).trans hx⟩

end ATG.PaperIVBalanced1078
