import CanonicalChoiceHull
import ChoiceHullCountable

namespace ATG.CanonicalChoiceHull
open ATG.TwoSorted ATG.TwoSorted.ChoiceHull
open ATG.CanonicalStrings ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section

def numeral (j : Nat) : canonicalCut.Num := ⟨standard j,std_poly j⟩
def candidate (j : Nat) : canonicalCut.Str :=
  getS seeds (run seeds ambientComp ((Encodable.decode j : Option Term).getD (.sseed 0)))

/-- External diagonal bits, not a named function of the term hull. -/
def opposite (j : Nat) : Bool := by
  classical
  exact decide (¬ canonicalCut.bit (numeral j) (candidate j))

def diagPrefix (i : Nat) : List Bool := List.ofFn (fun j : Fin i => opposite j.val)
def diagonalRaw : S := ofStrings (fun i => diagPrefix i)
def diagonal : canonicalCut.Str :=
  ⟨trimS diagonalRaw,trimS_canon _,
    poly_initial (show Poly (Len diagonalRaw) from by
      have h : Len diagonalRaw = infinite := by
        change ofSeq (fun i => (diagPrefix i).length) = ofSeq id
        congr
        funext i
        simp [diagPrefix,id]
      rw [h]; exact infinite_poly) (trimS_length _)⟩

theorem diagonal_bit (j : Nat) :
    canonicalCut.bit (numeral j) diagonal ↔ ¬ canonicalCut.bit (numeral j) (candidate j) := by
  change Bit (standard j) (trimS diagonalRaw) ↔ _
  rw [trimS_bit]
  change (∀ᶠ i in (U : Filter Nat), rawBit j (diagPrefix i)) ↔ _
  have he : ∀ᶠ i in (U : Filter Nat), j < i := eventually_above j
  have hb : ∀ i, j < i → (rawBit j (diagPrefix i) ↔ opposite j=true) := by
    intro i hi
    simp [diagPrefix,rawBit,hi]
  have hiff : (∀ᶠ i in (U : Filter Nat), rawBit j (diagPrefix i)) ↔ opposite j=true := by
    constructor
    · intro h
      exact Filter.eventually_const.mp ((h.and he).mono fun i hh => (hb i hh.2).mp hh.1)
    · intro h
      exact he.mono fun i hi => (hb i hi).mpr h
  rw [hiff]
  simp [opposite]

/-- A concrete represented ambient string is outside the actual term hull.
No countable abstract submodel existence premise is used. -/
theorem diagonal_omitted : ¬ ∃ x : actualHull.Str, (emb seeds ambientComp).str x = diagonal := by
  rintro ⟨x,hx⟩
  obtain ⟨t,ht⟩ := x.property
  let j := Encodable.encode t
  have hc : candidate j = diagonal := by
    unfold candidate j
    rw [Encodable.encodek]
    simp only [Option.getD_some,ht,getS]
    exact hx
  have h := diagonal_bit j
  rw [hc] at h
  exact (fun hp => h.mp hp hp) (h.mpr (fun hp => h.mp hp hp))

#print axioms diagonal_bit
#print axioms diagonal_omitted
end
end ATG.CanonicalChoiceHull
