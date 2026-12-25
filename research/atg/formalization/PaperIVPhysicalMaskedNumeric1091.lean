import PaperIVPhysicalMaskedUpdate1091
namespace ATG.PaperIVPhysical1091
open PNP.TM ATG.PaperIVPhysical1090
open ATG.PaperIVCoordinate1088 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

def conditionalSum (b : Bool) (x y : List Bool) : List Bool :=
  if b then (addPass x y false).bits else x

theorem conditionalSum_value (b : Bool) (x y : List Bool)
    (h:x.length=y.length) (hs:decodeBits x+decodeBits y<2^x.length) :
    (conditionalSum b x y).length=x.length ∧
      decodeBits (conditionalSum b x y)=decodeBits x+(if b then decodeBits y else 0) := by
  cases b
  · simp [conditionalSum]
  · obtain ⟨hl,_,_⟩ := addPass_exact x y false h
    obtain ⟨_,he⟩ := addPass_no_overflow x y h hs
    simpa [conditionalSum] using And.intro hl he

/-- At the same exact clock, actual tape cells realize the desired
ordinary selected-summand numerical update if no overflow can occur.
The numerical values are proof-side interpretations, not native
machine registers. -/
theorem native_masked_update_numeric (b : Bool) (x y : List Bool)
    (h:x.length=y.length) (hs:decodeBits x+decodeBits y<2^x.length) :
    ∃ z : List Bool, z.length=x.length ∧
      decodeBits z=decodeBits x+(if b then decodeBits y else 0) ∧
      steps updateMachine (initConfig updateMachine (b::prepareBits x y)) (6*x.length+4)=
        ⟨.halted .accept,tapeAt [.blank] (prepareRows z y++[.blank])⟩ := by
  obtain ⟨hl,he⟩ := conditionalSum_value b x y h hs
  exact ⟨conditionalSum b x y,hl,he,native_masked_update b x y h⟩

/-- For the actual weighted-sum bit-pass recurrence, one native
conditional update produces exactly the next accumulator (including
the branch that skips a weight). This bridges the verified physical
update to the existing sum algorithm, not yet to a raw full-query
machine. -/
theorem native_sumPass_step (b : Bool) (x y : List Bool)
    (ws : List (List Bool)) (bs : List Bool) (h:x.length=y.length) :
    ∃ z : List Bool, (sumPass (y::ws) (b::bs) x).bits=(sumPass ws bs z).bits ∧
      steps updateMachine (initConfig updateMachine (b::prepareBits x y)) (6*x.length+4)=
        ⟨.halted .accept,tapeAt [.blank] (prepareRows z y++[.blank])⟩ := by
  refine ⟨conditionalSum b x y,?_,native_masked_update b x y h⟩
  cases b <;> rfl

#print axioms conditionalSum_value
#print axioms native_masked_update_numeric
#print axioms native_sumPass_step
end ATG.PaperIVPhysical1091
