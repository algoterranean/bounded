import PaperIVCoordinateAccum1088
namespace ATG.PaperIVDecimalEmit1088
open ATG.BinaryPVCut ATG.PaperIVSeries1082.Word
open ATG.PaperIVCoordinate1077 ATG.PaperIVCoordinate1088 ATG.PaperIVCoordinate1087

/-- For small digit d, a finite-control lookup emits its bits, all
remaining bits zero. 5 ripple-carry scans implement 10a+d: doubling
to 2a, 4a, 8a, adding 2a, adding d. One further register-width pass
accounts for digit emission and reset; all carry scans include rewind. -/
def decimalStep (a : List Bool) (d : Nat) : Run :=
  let b := addPass a a false
  let c := addPass b.bits b.bits false
  let e := addPass c.bits c.bits false
  let f := addPass e.bits b.bits false
  let g := addPass f.bits (word a.length d) false
  ⟨g.bits, 2*(b.ticks+c.ticks+e.ticks+f.ticks+g.ticks)+2*(a.length+1)+1⟩

theorem decimalStep_exact (a : List Bool) (d : Nat)
    (h : d+10*decodeBits a<2^a.length) :
    (decimalStep a d).bits.length=a.length ∧
    (decimalStep a d).ticks=12*(a.length+1)+1 ∧
    decodeBits (decimalStep a d).bits=d+10*decodeBits a := by
  let b := addPass a a false
  let c := addPass b.bits b.bits false
  let e := addPass c.bits c.bits false
  let f := addPass e.bits b.bits false
  let g := addPass f.bits (word a.length d) false
  obtain ⟨bl,bt,_⟩ := addPass_exact a a false rfl
  obtain ⟨_,bv⟩ := addPass_no_overflow a a rfl (by omega)
  have bl' : b.bits.length=a.length := bl
  have bv' : decodeBits b.bits=2*decodeBits a := by dsimp [b]; omega
  obtain ⟨cl,ct,_⟩ := addPass_exact b.bits b.bits false rfl
  obtain ⟨_,cv⟩ := addPass_no_overflow b.bits b.bits rfl (by rw [bl',bv']; omega)
  have cl' : c.bits.length=a.length := cl.trans bl'
  have cv' : decodeBits c.bits=4*decodeBits a := by dsimp [c]; rw [cv,bv']; omega
  obtain ⟨el,et,_⟩ := addPass_exact c.bits c.bits false rfl
  obtain ⟨_,ev⟩ := addPass_no_overflow c.bits c.bits rfl (by rw [cl',cv']; omega)
  have el' : e.bits.length=a.length := el.trans cl'
  have ev' : decodeBits e.bits=8*decodeBits a := by dsimp [e]; rw [ev,cv']; omega
  obtain ⟨fl,ft,_⟩ := addPass_exact e.bits b.bits false (el'.trans bl'.symm)
  obtain ⟨_,fv⟩ := addPass_no_overflow e.bits b.bits (el'.trans bl'.symm) (by rw [el',ev',bv']; omega)
  have fl' : f.bits.length=a.length := fl.trans el'
  have fv' : decodeBits f.bits=10*decodeBits a := by dsimp [f]; rw [fv,ev',bv']; omega
  have wd : decodeBits (word a.length d)=d := decode_word_exact _ _ (by omega)
  have eqw : f.bits.length=(word a.length d).length := by rw [fl',word_length]
  obtain ⟨gl,gt,_⟩ := addPass_exact f.bits (word a.length d) false eqw
  obtain ⟨_,gv⟩ := addPass_no_overflow f.bits (word a.length d) eqw (by rw [fv',wd,fl']; omega)
  change g.bits.length=a.length ∧ 2*(b.ticks+c.ticks+e.ticks+f.ticks+g.ticks)+2*(a.length+1)+1=12*(a.length+1)+1 ∧ _
  refine ⟨gl.trans fl',?_,?_⟩
  · change b.ticks=a.length+1 at bt
    change c.ticks=b.bits.length+1 at ct
    change e.ticks=c.bits.length+1 at et
    change f.ticks=e.bits.length+1 at ft
    change g.ticks=f.bits.length+1 at gt
    rw [bt,ct,et,ft,gt,bl',cl',el',fl']
    omega
  · change decodeBits g.bits=d+10*decodeBits a
    dsimp [g]
    rw [gv,fv',wd]; omega

/-- Recursive tail-first traversal is Horner evaluation of the given
little-endian decimal digit list. At runtime only bounded-width bit
registers are manipulated, not 10^n or unbounded natural arithmetic. -/
def decimalRun (k : Nat) : List Nat → Run
  | [] => ⟨zeroReg k,k+1⟩
  | d::ds =>
    let a := decimalRun k ds
    let b := decimalStep a.bits d
    ⟨b.bits,a.ticks+b.ticks+1⟩

theorem decimalRun_exact (k : Nat) (ds : List Nat)
    (h : encodeDigits 10 ds<2^k) :
    (decimalRun k ds).bits.length=k ∧
    (decimalRun k ds).ticks=(12*(k+1)+2)*ds.length+k+1 ∧
    decodeBits (decimalRun k ds).bits=encodeDigits 10 ds := by
  induction ds with
  | nil => simp [decimalRun,zeroReg_length,zeroReg_decode,encodeDigits]
  | cons d ds ih =>
    have he : d+10*encodeDigits 10 ds<2^k := h
    obtain ⟨al,atick,av⟩ := ih (by omega)
    obtain ⟨bl,bt,bv⟩ := decimalStep_exact (decimalRun k ds).bits d (by rw [al,av]; exact he)
    refine ⟨bl.trans al,?_,?_⟩
    · change (decimalRun k ds).ticks+(decimalStep (decimalRun k ds).bits d).ticks+1=_
      rw [atick,bt,al,List.length_cons,Nat.mul_succ]
      ring
    · change decodeBits (decimalStep (decimalRun k ds).bits d).bits=_
      rw [bv,av]; rfl

theorem decimalRun_word (k : Nat) (ds : List Nat) (h : encodeDigits 10 ds<2^k) :
    (decimalRun k ds).bits=word k (encodeDigits 10 ds) := by
  obtain ⟨hl,_,hv⟩ := decimalRun_exact k ds h
  calc
    (decimalRun k ds).bits=word (decimalRun k ds).bits.length (decodeBits (decimalRun k ds).bits) :=
      (repack_exact _).symm
    _=word k (encodeDigits 10 ds) := by rw [hl,hv]

theorem decimalRow_word {j : Nat} (r : Fin j → Nat) (h : ∀ i,r i<10) :
    (decimalRun (4*j+1) (List.ofFn r)).bits=word (4*j+1) (digitCode r) ∧
    (decimalRun (4*j+1) (List.ofFn r)).ticks=(12*(4*j+2)+2)*j+4*j+2 := by
  have hdeg : digitCode r<2^(4*j+1) :=
    (digitCode_lt r h).trans_le ((decimal_bound_binary j).trans (by rw [pow_succ]; omega))
  have hh : encodeDigits 10 (List.ofFn r)<2^(4*j+1) := by rw [←digitCode_list]; exact hdeg
  refine ⟨by rw [decimalRun_word _ _ hh,←digitCode_list],?_⟩
  have htime := (decimalRun_exact _ _ hh).2.1
  simp only [List.length_ofFn] at htime
  rw [htime]
  ring

#print axioms decimalStep_exact
#print axioms decimalRun_exact
#print axioms decimalRun_word
#print axioms decimalRow_word
end ATG.PaperIVDecimalEmit1088
