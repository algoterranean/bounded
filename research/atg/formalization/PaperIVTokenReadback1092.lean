import PaperIVTokenChain1092
namespace ATG.PaperIVToken1092
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPack1091
open ATG.PaperIVCoordinate1088 ATG.BinaryPVCut

def binaryAddRun (x y : List Bool) : Config 54 :=
  steps (seq decodeMachine (seq packMachine (scanMachine addRule)))
    (initConfig (seq decodeMachine (seq packMachine (scanMachine addRule))) (registerInput x y))
    (decodePackClock x y+3*x.length+1)

def binaryAddOutput (x y : List Bool) : List Bool :=
  let conf := binaryAddRun x y
  outputBits (conf.tape.left.reverse.drop (packedLeft (initialPrefix x y) x.length).length)

theorem binaryAddOutput_exact (x y : List Bool) (h:x.length=y.length) :
    binaryAddOutput x y=(addPass x y false).bits := by
  unfold binaryAddOutput binaryAddRun
  rw [native_binary_add x y h]
  simp [finishAt,List.reverse_append,outputBits_filled,addOutput_eq]

theorem binary_add_readback (x y : List Bool) (h:x.length=y.length) :
    (binaryAddRun x y).state=.halted .accept ∧
    (binaryAddRun x y).tape.head=bitToSymbol (addPass x y false).carry ∧
    (binaryAddRun x y).tape.right=[] ∧
    binaryAddOutput x y=(addPass x y false).bits := by
  unfold binaryAddRun
  rw [native_binary_add x y h]
  exact ⟨rfl,rfl,rfl,binaryAddOutput_exact x y h⟩

theorem binary_add_numeric (x y : List Bool) (h:x.length=y.length) :
    decodeBits x+decodeBits y =
      decodeBits (binaryAddOutput x y)+2^x.length*(decide ((binaryAddRun x y).tape.head=.one)).toNat := by
  obtain ⟨_,hh,_,ho⟩ := binary_add_readback x y h
  rw [hh,ho]
  obtain ⟨_,_,he⟩ := addPass_exact x y false h
  cases hcarry:(addPass x y false).carry <;> simp [hcarry,bitToSymbol] at he ⊢ <;> exact he

theorem binary_add_no_overflow (x y : List Bool) (h:x.length=y.length)
    (hv:decodeBits x+decodeBits y<2^x.length) :
    decodeBits (binaryAddOutput x y)=decodeBits x+decodeBits y ∧
    (binaryAddRun x y).tape.head=.zero := by
  obtain ⟨hc,hs⟩ := addPass_no_overflow x y h hv
  rw [binaryAddOutput_exact x y h,(binary_add_readback x y h).2.1,hc]
  exact ⟨hs,rfl⟩

#print axioms binaryAddOutput_exact
#print axioms binary_add_readback
#print axioms binary_add_numeric
#print axioms binary_add_no_overflow
end ATG.PaperIVToken1092
