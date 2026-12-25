import PaperIVCoordinateBitSteps1088

/-! Composed streaming bit-register routines. A pass cost includes the
forward synchronous ticks plus a conservative return/rewind allowance
equal to the pass length. Control branches consume a tick. Registers are
actual bit lists, not natural-number arithmetic primitives. -/
namespace ATG.PaperIVCoordinate1088
open ATG.BinaryPVCut ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1077
set_option linter.unusedSectionVars false
structure Run where
  bits : List Bool
  ticks : Nat

def sumPass : List (List Bool) → List Bool → List Bool → Run
  | w::ws,true::bs,a =>
    let z := addPass a w false
    let r := sumPass ws bs z.bits
    ⟨r.bits,r.ticks + 2*z.ticks + 1⟩
  | _::ws,false::bs,a =>
    let r := sumPass ws bs a
    ⟨r.bits,r.ticks+1⟩
  | _,_,a => ⟨a,1⟩

theorem sumPass_exact (ws : List (List Bool)) (bs a : List Bool)
    (hwidth : ∀ w∈ws,w.length=a.length)
    (hbound : decodeBits a+(ws.map decodeBits).sum < 2^a.length) :
    (sumPass ws bs a).bits.length=a.length ∧
    (sumPass ws bs a).ticks≤(2*(a.length+1)+1)*ws.length+1 ∧
    decodeBits (sumPass ws bs a).bits=decodeBits a+weightedSum (ws.map decodeBits) bs := by
  induction ws generalizing bs a with
  | nil => simp [sumPass,weightedSum]
  | cons w ws ih =>
    have hw := hwidth w (by simp)
    have hrest : ∀ u∈ws,u.length=a.length := fun u hu=>hwidth u (by simp [hu])
    simp only [List.map_cons,List.sum_cons] at hbound
    cases bs with
    | nil => simp [sumPass,weightedSum]
    | cons b bs =>
      cases b
      · obtain ⟨hl,ht,he⟩ := ih bs a hrest (by omega)
        refine ⟨hl,?_,?_⟩
        · change (sumPass ws bs a).ticks+1 ≤ (2*(a.length+1)+1)*(ws.length+1)+1
          rw [Nat.mul_succ]
          omega
        · simpa [sumPass,weightedSum] using he
      · obtain ⟨hl,ht,_⟩ := addPass_exact a w false hw.symm
        obtain ⟨_,he⟩ := addPass_no_overflow a w hw.symm (by omega)
        obtain ⟨hl',ht',he'⟩ := ih bs (addPass a w false).bits
          (by intro u hu; rw [hl]; exact hrest u hu) (by rw [hl,he]; omega)
        refine ⟨by simpa [sumPass,hl] using hl',?_,?_⟩
        · change (sumPass ws bs (addPass a w false).bits).ticks+2*(addPass a w false).ticks+1 ≤ (2*(a.length+1)+1)*(ws.length+1)+1
          rw [Nat.mul_succ]
          rw [hl] at ht'
          omega
        · simp [sumPass,weightedSum,he',he,Nat.add_assoc]

def scalePass (triple : Bool) (a : List Bool) : Run :=
  let z := addPass a a false
  if triple then
    let y := addPass z.bits a false
    ⟨y.bits,2*(z.ticks+y.ticks)+1⟩
  else ⟨z.bits,2*z.ticks+1⟩

def radix (triple : Bool) : Nat := if triple then 3 else 2

theorem scalePass_exact (triple : Bool) (a : List Bool)
    (h : decodeBits a*radix triple < 2^a.length) :
    (scalePass triple a).bits.length=a.length ∧
    (scalePass triple a).ticks≤4*(a.length+1)+1 ∧
    decodeBits (scalePass triple a).bits=decodeBits a*radix triple := by
  obtain ⟨hl,ht,_⟩ := addPass_exact a a false rfl
  have hsum : decodeBits a+decodeBits a<2^a.length := by
    cases triple <;> simp [radix] at h <;> omega
  obtain ⟨_,he⟩ := addPass_no_overflow a a rfl hsum
  cases triple
  · simp [scalePass,radix,hl,ht,he]
    omega
  · have hs : decodeBits (addPass a a false).bits + decodeBits a<2^(addPass a a false).bits.length := by
      rw [he,hl]
      simp [radix] at h
      omega
    obtain ⟨hl',ht',_⟩ := addPass_exact (addPass a a false).bits a false hl
    obtain ⟨_,he'⟩ := addPass_no_overflow (addPass a a false).bits a hl hs
    simp [scalePass,radix,hl,ht,hl',ht',he',he]
    omega

def powPass (triple : Bool) : Nat → List Bool → Run
  | 0,a => ⟨a,1⟩
  | n+1,a =>
    let z := scalePass triple a
    let r := powPass triple n z.bits
    ⟨r.bits,r.ticks+z.ticks+1⟩

theorem powPass_exact (triple : Bool) (n : Nat) (a : List Bool)
    (h : decodeBits a * (radix triple)^n < 2^a.length) :
    (powPass triple n a).bits.length=a.length ∧
    (powPass triple n a).ticks≤(4*(a.length+1)+2)*n+1 ∧
    decodeBits (powPass triple n a).bits=decodeBits a*(radix triple)^n := by
  induction n generalizing a with
  | zero => simp [powPass]
  | succ n ih =>
    have hp : 0<(radix triple)^n := by cases triple <;> simp [radix] <;> positivity
    have hr : decodeBits a * radix triple < 2^a.length := by
      have hm := Nat.le_mul_of_pos_right (decodeBits a*radix triple) hp
      apply lt_of_le_of_lt hm
      simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    obtain ⟨hl,ht,he⟩ := scalePass_exact triple a hr
    have h' : decodeBits (scalePass triple a).bits*(radix triple)^n<2^(scalePass triple a).bits.length := by
      rw [hl,he]
      simpa [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    obtain ⟨hl',ht',he'⟩ := ih _ h'
    refine ⟨by simpa [powPass,hl] using hl',?_,?_⟩
    · change (powPass triple n (scalePass triple a).bits).ticks+(scalePass triple a).ticks+1 ≤ (4*(a.length+1)+2)*(n+1)+1
      rw [Nat.mul_succ]
      rw [hl] at ht'
      omega
    · simp [powPass,he',he,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def zeroReg (k : Nat) : List Bool := List.replicate k false
def oneReg (k : Nat) : List Bool := match k with
  | 0 => []
  | n+1 => true::zeroReg n

theorem zeroReg_decode (k : Nat) : decodeBits (zeroReg k)=0 := by
  induction k with
  | zero=>rfl
  | succ k ih => simpa [zeroReg,List.replicate_succ,decodeBits] using ih

theorem oneReg_decode (k : Nat) (hk : 0<k) : decodeBits (oneReg k)=1 := by
  cases k with
  | zero=>omega
  | succ k=>simp [oneReg,decodeBits,zeroReg_decode]

theorem zeroReg_length (k : Nat) : (zeroReg k).length=k := by simp [zeroReg]
theorem oneReg_length (k : Nat) : (oneReg k).length=k := by cases k <;> simp [oneReg,zeroReg]

def pad (k : Nat) (w : List Bool) : List Bool := w++zeroReg (k-w.length)

theorem pad_exact (k : Nat) (w : List Bool) (hk : w.length≤k) :
    (pad k w).length=k ∧ decodeBits (pad k w)=decodeBits w := by
  constructor
  · simp [pad,zeroReg]; omega
  · simp [pad,decode_append,zeroReg_decode]

#print axioms sumPass_exact
#print axioms scalePass_exact
#print axioms powPass_exact
#print axioms zeroReg_decode
#print axioms oneReg_decode
#print axioms pad_exact
end ATG.PaperIVCoordinate1088
