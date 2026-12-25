import PaperIVPhysicalPass1090

namespace ATG.PaperIVPhysical1090
open PNP.TM
open ATG.PaperIVCoordinate1088 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

def prepareBits : List Bool → List Bool → List Bool
  | a::as,b::bs => a::b::false::prepareBits as bs
  | _,_ => []

theorem prepareBits_map (x y : List Bool) :
    (prepareBits x y).map bitToSymbol=prepareRows x y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys => simp [prepareBits,prepareRows,ih,bitToSymbol]

theorem prepareBits_length (x y : List Bool) (h:x.length=y.length) :
    (prepareBits x y).length=3*x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp [prepareBits]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      simp [prepareBits,ih ys (by simpa using h)]
      omega

theorem init_eq (rule : ScanRule) (x y : List Bool) :
    initConfig (scanMachine rule) (prepareBits x y)=startAt [] (prepareRows x y) false := by
  have h (w : List Bool) : initTape w=tapeAt [] (w.map bitToSymbol) := by
    cases w <;> rfl
  unfold initConfig startAt
  rw [h,prepareBits_map]
  rfl

def outputBits : List Symbol → List Bool
  | _::_::z::zs => (z==.one)::outputBits zs
  | _ => []

def scanOutput (rule : ScanRule) : List Bool → List Bool → Bool → List Bool
  | a::as,b::bs,c => rule.output a b c :: scanOutput rule as bs (rule.advance a b c)
  | _,_,_ => []

theorem outputBits_filled (rule : ScanRule) (x y : List Bool) (c : Bool) :
    outputBits (filledRows rule x y c)=scanOutput rule x y c := by
  induction x generalizing y c with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [filledRows,outputBits,scanOutput,ih]
      cases rule.output a b c <;> rfl

def addRule : ScanRule := ⟨maj,xor3⟩
def lessNext (a b c : Bool) : Bool := if a=b then c else !a && b
def compareRule : ScanRule := ⟨lessNext,fun _ _ _=>false⟩

theorem addControl_eq (x y : List Bool) (c : Bool) :
    finalControl addRule x y c=(addPass x y c).carry := by
  induction x generalizing y c with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys => exact ih ys (maj a b c)

theorem addOutput_eq (x y : List Bool) (c : Bool) :
    scanOutput addRule x y c=(addPass x y c).bits := by
  induction x generalizing y c with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      simp only [scanOutput,addPass]
      change xor3 a b c :: scanOutput addRule xs ys (maj a b c) = _
      rw [ih]

theorem compareControl_eq (x y : List Bool) (c : Bool) :
    finalControl compareRule x y c=(comparePass x y c).less := by
  induction x generalizing y c with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys => exact ih ys (lessNext a b c)

def physicalRun (rule : ScanRule) (x y : List Bool) : Config 10 :=
  steps (scanMachine rule) (initConfig (scanMachine rule) (prepareBits x y))
    ((prepareBits x y).length+1)

/-- Actual PNP machine starting from its standard binary-input initializer,
decodes the literal output cells, and returns the carry in a physical
tape cell. Requires exactly arranged equally wide input registers. -/
theorem native_add_pass (x y : List Bool) (h:x.length=y.length) :
    let conf := physicalRun addRule x y
    conf.state=.halted .accept ∧
      outputBits conf.tape.left.reverse=(addPass x y false).bits ∧
      conf.tape.head=bitToSymbol (addPass x y false).carry ∧
      conf.tape.right=[] ∧
      (prepareBits x y).length+1=3*x.length+1 := by
  dsimp only [physicalRun]
  rw [prepareBits_length x y h,init_eq,physical_scan addRule x y [] false h]
  simp [finishAt, outputBits_filled, addOutput_eq,addControl_eq]

/-- Native comparison's final Boolean is the bit at the actual head;
the machine needs no decoded arithmetic or unbounded integer register. -/
theorem native_compare_pass (x y : List Bool) (h:x.length=y.length) :
    let conf := physicalRun compareRule x y
    conf.state=.halted .accept ∧
      conf.tape.head=bitToSymbol (comparePass x y false).less ∧
      conf.tape.right=[] ∧
      (prepareBits x y).length+1=3*x.length+1 := by
  dsimp only [physicalRun]
  rw [prepareBits_length x y h,init_eq,physical_scan compareRule x y [] false h]
  simp [finishAt,compareControl_eq]

theorem native_add_numeric (x y : List Bool) (h:x.length=y.length) :
    let conf := physicalRun addRule x y
    decodeBits x+decodeBits y =
      decodeBits (outputBits conf.tape.left.reverse) +
        2^x.length*(decide (conf.tape.head=.one)).toNat := by
  dsimp only
  obtain ⟨_,hob,hcb,_,_⟩ := native_add_pass x y h
  rw [hob,hcb]
  obtain ⟨_,_,he⟩ := addPass_exact x y false h
  cases hh : (addPass x y false).carry <;> simp [hh,bitToSymbol] at he ⊢ <;> exact he

theorem native_compare_numeric (x y : List Bool) (h:x.length=y.length) :
    (physicalRun compareRule x y).tape.head=.one ↔ decodeBits x<decodeBits y := by
  obtain ⟨_,hc,_,_⟩ := native_compare_pass x y h
  rw [hc]
  obtain ⟨_,he⟩ := comparePass_exact x y false h
  cases hh:(comparePass x y false).less <;> simp [hh,bitToSymbol] at he ⊢ <;> exact he

#print axioms prepareBits_map
#print axioms prepareBits_length
#print axioms init_eq
#print axioms outputBits_filled
#print axioms addControl_eq
#print axioms addOutput_eq
#print axioms compareControl_eq
#print axioms native_add_pass
#print axioms native_compare_pass
#print axioms native_add_numeric
#print axioms native_compare_numeric
end ATG.PaperIVPhysical1090
