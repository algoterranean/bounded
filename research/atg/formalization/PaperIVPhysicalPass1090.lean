import PaperIVCoordinateBitSteps1088
import PNP.TM.Execution

/-! Physical one-tape bit passes on the actual PNP zipper semantics.
The prepared tape is a sequence of three binary cells per row (x,y,
output placeholder zero), followed by the true blank. A fixed ten-state
machine reads x, reads y, writes the output, and moves right. The final
blank is overwritten with the final control bit before accepting. -/
namespace ATG.PaperIVPhysical1090
open PNP.TM
open ATG.PaperIVCoordinate1088 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

structure ScanRule where
  advance : Bool → Bool → Bool → Bool
  output : Bool → Bool → Bool → Bool

def q0 (c : Bool) : Fin 10 := ⟨c.toNat,by cases c <;> decide⟩
def q1 (c a : Bool) : Fin 10 := ⟨2+2*c.toNat+a.toNat,by cases c <;> cases a <;> decide⟩
def q2 (c z : Bool) : Fin 10 := ⟨6+2*c.toNat+z.toNat,by cases c <;> cases z <;> decide⟩

def reject (s : Symbol) : Transition 10 :=
  ⟨.halted .reject,s,.stay⟩

def readA (c : Bool) (s : Symbol) : Transition 10 :=
  match s with
  | .zero => ⟨.running (q1 c false),s,.right⟩
  | .one => ⟨.running (q1 c true),s,.right⟩
  | .blank => ⟨.halted .accept,bitToSymbol c,.stay⟩
  | .mark => reject s

def readB (rule : ScanRule) (c a : Bool) (s : Symbol) : Transition 10 :=
  match s with
  | .zero => ⟨.running (q2 (rule.advance a false c) (rule.output a false c)),s,.right⟩
  | .one => ⟨.running (q2 (rule.advance a true c) (rule.output a true c)),s,.right⟩
  | _ => reject s

def writeZ (c z : Bool) (s : Symbol) : Transition 10 :=
  match s with
  | .zero => ⟨.running (q0 c),bitToSymbol z,.right⟩
  | _ => reject s

def transition (rule : ScanRule) (q : Fin 10) : Symbol → Transition 10 :=
  match q.val with
  | 0 => readA false
  | 1 => readA true
  | 2 => readB rule false false
  | 3 => readB rule false true
  | 4 => readB rule true false
  | 5 => readB rule true true
  | 6 => writeZ false false
  | 7 => writeZ false true
  | 8 => writeZ true false
  | 9 => writeZ true true
  | _ => reject

def scanMachine (rule : ScanRule) : TM 10 :=
  ⟨transition rule,q0 false⟩

def tapeAt (L R : List Symbol) : Tape :=
  match R with
  | [] => ⟨L,.blank,[]⟩
  | a::as => ⟨L,a,as⟩

def startAt (L R : List Symbol) (c : Bool) : Config 10 :=
  ⟨.running (q0 c),tapeAt L R⟩

def finishAt (L : List Symbol) (c : Bool) : Config 10 :=
  ⟨.halted .accept,⟨L,bitToSymbol c,[]⟩⟩

theorem transition_q0 (rule : ScanRule) (c : Bool) (s : Symbol) :
    (scanMachine rule).transition (q0 c) s=readA c s := by
  cases c <;> rfl

theorem transition_q1 (rule : ScanRule) (c a : Bool) (s : Symbol) :
    (scanMachine rule).transition (q1 c a) s=readB rule c a s := by
  cases c <;> cases a <;> rfl

theorem transition_q2 (rule : ScanRule) (c z : Bool) (s : Symbol) :
    (scanMachine rule).transition (q2 c z) s=writeZ c z s := by
  cases c <;> cases z <;> rfl

theorem step_A (rule : ScanRule) (L R : List Symbol) (a : Bool) (c : Bool) :
    step (scanMachine rule) (startAt L (bitToSymbol a::R) c) =
      ⟨.running (q1 c a),tapeAt (bitToSymbol a::L) R⟩ := by
  cases R <;> cases a <;> cases c <;> rfl

theorem step_B (rule : ScanRule) (L R : List Symbol) (a b c : Bool) :
    step (scanMachine rule) ⟨.running (q1 c a),tapeAt L (bitToSymbol b::R)⟩ =
      ⟨.running (q2 (rule.advance a b c) (rule.output a b c)),tapeAt (bitToSymbol b::L) R⟩ := by
  cases R <;> cases a <;> cases b <;> cases c <;> rfl

theorem step_Z (rule : ScanRule) (L R : List Symbol) (c z : Bool) :
    step (scanMachine rule) ⟨.running (q2 c z),tapeAt L (.zero::R)⟩ =
      startAt (bitToSymbol z::L) R c := by
  cases R <;> cases c <;> cases z <;> rfl

theorem step_finish (rule : ScanRule) (L : List Symbol) (c : Bool) :
    step (scanMachine rule) (startAt L [] c)=finishAt L c := by
  cases c <;> rfl

theorem physical_row (rule : ScanRule) (L R : List Symbol) (a b c : Bool) :
    steps (scanMachine rule)
      (startAt L (bitToSymbol a::bitToSymbol b::.zero::R) c) 3 =
    startAt (bitToSymbol (rule.output a b c)::bitToSymbol b::bitToSymbol a::L) R
      (rule.advance a b c) := by
  change step _ (step _ (step _ _))=_
  simp only [steps_zero]
  rw [step_A,step_B,step_Z]

def prepareRows : List Bool → List Bool → List Symbol
  | a::as,b::bs => bitToSymbol a::bitToSymbol b::.zero::prepareRows as bs
  | _,_ => []

def filledRows (rule : ScanRule) : List Bool → List Bool → Bool → List Symbol
  | a::as,b::bs,c =>
    bitToSymbol a::bitToSymbol b::bitToSymbol (rule.output a b c)::
      filledRows rule as bs (rule.advance a b c)
  | _,_,_ => []

def finalControl (rule : ScanRule) : List Bool → List Bool → Bool → Bool
  | a::as,b::bs,c => finalControl rule as bs (rule.advance a b c)
  | _,_,c => c

/-- Actual native finite machine, exact physical transition count and
all overwritten cells, preserved x/y cells, and final state bit. -/
theorem physical_scan (rule : ScanRule) (x y : List Bool) (L : List Symbol) (c : Bool)
    (h : x.length=y.length) :
    steps (scanMachine rule) (startAt L (prepareRows x y) c) (3*x.length+1) =
      finishAt ((filledRows rule x y c).reverse++L) (finalControl rule x y c) := by
  induction x generalizing y L c with
  | nil =>
    cases y with
    | nil => simpa [prepareRows,filledRows,finalControl,steps] using step_finish rule L c
    | cons => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hxy : xs.length=ys.length := by simpa using h
      simp only [prepareRows,List.length_cons,filledRows,finalControl]
      rw [show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,steps_add,physical_row]
      rw [ih ys _ _ hxy]
      simp [List.reverse_cons,List.append_assoc]

#print axioms transition_q0
#print axioms transition_q1
#print axioms transition_q2
#print axioms step_A
#print axioms step_B
#print axioms step_Z
#print axioms step_finish
#print axioms physical_row
#print axioms physical_scan
end ATG.PaperIVPhysical1090
