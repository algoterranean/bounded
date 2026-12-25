import PaperIVCoordinateRawParser1088

/-! Complete logical bit-stream verifier for the original C1087 serialized
query and proposed mask. Parsing is actual unary/header/word reading,
register preparation is zero padding of those actual words, and all
arithmetic follows the finite-control passes. The budget charges separate
length-counter sweeps, row padding/copy preparation, head returns, and
the exact primitive tick bounds. This is a compositional bit-tape pass
model, not yet a compiled PNP single-tape machine or native clock theorem. -/
namespace ATG.PaperIVCoordinate1088
open ATG.BinaryPVCut ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1087

theorem pad_word (k : Nat) (w : List Bool) (h : w.length≤k) :
    pad k w=word k (decodeBits w) := by
  obtain ⟨hl,he⟩ := pad_exact k w h
  have hh := repack_exact (pad k w)
  rw [hl,he] at hh
  exact hh.symm

def verifyRaw (triple : Bool) (input mask : List Bool) : Bool × Nat :=
  let p := rawDecode input
  match p.1 with
  | none => (false,p.2+2*(input.length+1))
  | some r =>
    let k := 2*input.length+1
    let z := verifyParsed triple k r.depth (pad k r.target)
      (r.weights.map (pad k)) mask
    (z.1,p.2+z.2+4*(k+1)*(r.weights.length+1)+4*(input.length+1))

theorem verifyRaw_exact (triple : Bool) (input mask : List Bool) :
    (verifyRaw triple input mask).1=verify (radix triple) input mask ∧
      (verifyRaw triple input mask).2≤140*(input.length+1)^2 := by
  have hdec := rawDecode_exact input
  have hcost := rawDecode_budget input
  unfold verifyRaw
  dsimp only
  cases hp : (rawDecode input).1 with
  | none =>
    have hn : decode input=none := hdec.symm.trans (by simp [hp])
    simp [hp,verify,hn]
    nlinarith
  | some r =>
    have hd : decode input=some r.query := hdec.symm.trans (by simp [hp])
    obtain ⟨ht,hw⟩ := rawDecode_width input r hp
    let k:=2*input.length+1
    have ht' : pad k r.target=word k r.query.target :=
      pad_word k _ (by dsimp [k]; omega)
    have hw' : r.weights.map (pad k)=r.query.weights.map (word k) := by
      unfold RawQuery.query
      simp only [List.map_map]
      apply List.map_congr_left
      intro w hm
      exact pad_word k _ (by have h:=hw w hm; dsimp [k]; omega)
    obtain ⟨hex,hver⟩ := verifyParsed_matches_decode triple input mask r.query hd
    have hs : r.weights.length≤ input.length := by
      have h := (decode_polynomial_bounds input r.query hd).2.1
      simpa [RawQuery.query] using h
    simp only [hp]
    change (verifyParsed triple k r.depth (pad k r.target) (r.weights.map (pad k)) mask).1=_ ∧ _
    rw [ht',hw']
    refine ⟨hex,?_⟩
    have hpad : 4*(k+1)*(r.weights.length+1)≤8*(input.length+1)^2 := by
      have hh := Nat.mul_le_mul (show 4*(k+1)≤8*(input.length+1) by dsimp [k]; omega)
        (show r.weights.length+1≤ input.length+1 by omega)
      exact hh.trans_eq (by ring)
    have he : (verifyParsed triple k r.depth (word k r.query.target) (r.query.weights.map (word k)) mask).2
        ≤100*(input.length+1)^2 := by exact hver
    dsimp [k] at hpad he ⊢
    nlinarith

#print axioms pad_word
#print axioms verifyRaw_exact
end ATG.PaperIVCoordinate1088
