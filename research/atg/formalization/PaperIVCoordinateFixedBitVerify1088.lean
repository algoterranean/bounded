import PaperIVCoordinateRawVerify1088
import PaperIVFixedWitness1088

namespace ATG.PaperIVCoordinate1088
open ATG.PaperIVCoordinate1087
set_option linter.unusedSectionVars false

def lengthBits : List Bool → List Bool → Bool × Nat
  | [],[] => (true,1)
  | _::xs,_::ys => let z:=lengthBits xs ys; (z.1,z.2+1)
  | _,_ => (false,1)

theorem lengthBits_exact (xs ys : List Bool) :
    (lengthBits xs ys).2≤xs.length+1 ∧
    ((lengthBits xs ys).1=true ↔ ys.length=xs.length) := by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp [lengthBits]
  | cons b xs ih=>
    cases ys with
    | nil=>simp [lengthBits]
    | cons c ys=>
      obtain ⟨ht,he⟩ := ih ys
      exact ⟨by simp [lengthBits]; omega,by simpa [lengthBits] using he⟩

def zeroPass : List Bool → Bool × Nat
  | []=>(true,1)
  | b::bs=>let z:=zeroPass bs; (!b && z.1,z.2+1)

theorem zeroPass_exact (xs : List Bool) :
    (zeroPass xs).2=xs.length+1 ∧ ((zeroPass xs).1=true ↔ xs=List.replicate xs.length false) := by
  induction xs with
  | nil=>simp [zeroPass]
  | cons b xs ih=>
    cases b <;> simp [zeroPass,List.replicate_succ,ih.1,ih.2]

/-- Exact fixed input-length-mask verifier with explicit prefix and
zero-tail scans. The original raw verifier is executed on the prefix.
Length mismatch is rejected without traversing an unbounded witness. -/
def fixedBitVerify (triple : Bool) (input w : List Bool) : Bool × Nat :=
  let l:=lengthBits input w
  if !l.1 then (false,l.2+1) else
  let p:=rawDecode input
  match p.1 with
  | none => (false,l.2+p.2+1)
  | some r =>
    let h:=takePass r.weights.length w
    match h.1 with
    | none => (false,l.2+p.2+h.2+1)
    | some (mask,tail) =>
      let z:=zeroPass tail
      let v:=verifyRaw triple input mask
      (z.1 && v.1,l.2+p.2+2*h.2+z.2+v.2+4)

theorem fixedBitVerify_exact (triple : Bool) (input w : List Bool) :
    (fixedBitVerify triple input w).1 =
      ATG.PaperIVFixedWitness1088.fixedVerify (radix triple) input w ∧
    (fixedBitVerify triple input w).2 ≤ 180*(input.length+1)^2 := by
  obtain ⟨hlT,hlE⟩ := lengthBits_exact input w
  have hpT := rawDecode_budget input
  have hpE := rawDecode_exact input
  by_cases hl : w.length=input.length
  · have hb := hlE.mpr hl
    unfold fixedBitVerify
    dsimp only
    simp only [hb,Bool.not_true,Bool.false_eq_true,if_false]
    cases hp : (rawDecode input).1 with
    | none=>
      have hd : decode input=none := hpE.symm.trans (by simp [hp])
      simp [ATG.PaperIVFixedWitness1088.fixedVerify,hd]
      nlinarith
    | some r=>
      have hd : decode input=some r.query := hpE.symm.trans (by simp [hp])
      have hs : r.weights.length≤ input.length := by
        have h := (decode_polynomial_bounds input r.query hd).2.1
        simpa [RawQuery.query] using h
      have hs' : r.weights.length≤w.length := hl.symm ▸ hs
      obtain ⟨htE,htT⟩ := takePass_exact r.weights.length w
      rw [if_pos hs'] at htE
      obtain ⟨hzT,hzE⟩ := zeroPass_exact (w.drop r.weights.length)
      obtain ⟨hvE,hvT⟩ := verifyRaw_exact triple input (w.take r.weights.length)
      have hpad : w.drop r.weights.length=List.replicate (w.drop r.weights.length).length false ↔
          w=ATG.PaperIVFixedWitness1088.pad input.length (w.take r.weights.length) := by
        have htake : (w.take r.weights.length).length=r.weights.length := by simp [Nat.min_eq_left hs']
        have hdrop : (w.drop r.weights.length).length=input.length-r.weights.length := by simp [hl]
        rw [hdrop]
        constructor
        · intro h
          unfold ATG.PaperIVFixedWitness1088.pad
          rw [htake,←h,List.take_append_drop]
        · intro h
          have hh := congrArg (List.drop r.weights.length) h
          have hx : (ATG.PaperIVFixedWitness1088.pad input.length (w.take r.weights.length)).drop r.weights.length = List.replicate (input.length-r.weights.length) false := by
            unfold ATG.PaperIVFixedWitness1088.pad
            simpa [htake] using (List.drop_length_add_append (l₁:=w.take r.weights.length) (l₂:=List.replicate (input.length-(w.take r.weights.length).length) false) 0)
          exact hh.trans hx
      simp only [hp,htE]
      refine ⟨?_,?_⟩
      · apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true,hzE,hpad,hvE]
        simp [ATG.PaperIVFixedWitness1088.fixedVerify,hd,hl,RawQuery.query]
      · have htlen : (w.drop r.weights.length).length≤ input.length := by simp [hl]
        nlinarith
  · have hb : (lengthBits input w).1=false := by
      cases he : (lengthBits input w).1
      · rfl
      · exact False.elim (hl (hlE.mp he))
    unfold fixedBitVerify
    dsimp only
    simp only [hb,Bool.not_false,if_true]
    cases hd : decode input <;> simp [ATG.PaperIVFixedWitness1088.fixedVerify,hd,hl] <;> nlinarith

#print axioms lengthBits_exact
#print axioms zeroPass_exact
#print axioms fixedBitVerify_exact
end ATG.PaperIVCoordinate1088
