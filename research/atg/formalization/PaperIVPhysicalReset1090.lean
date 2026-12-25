import PaperIVPhysicalCompose1090
namespace ATG.PaperIVPhysical1090
open PNP.TM

/-- Six-state reverse sweep moves each result bit into the first input
cell, leaves the second input bit unchanged, and restores the third cell
to zero. The final carry is discarded; the last cell is restored to
blank. The operation prepares another equally wide pass. -/
def resetQ (i : Nat) (h:i<6) : MachineState 6 := .running ⟨i,h⟩
def resetReject (s : Symbol) : Transition 6 := ⟨.halted .reject,s,.stay⟩
def resetTransition (q : Fin 6) (s : Symbol) : Transition 6 :=
  match q.val with
  | 0 => match s with
    | .zero | .one => ⟨resetQ 1 (by decide),.blank,.left⟩
    | _ => resetReject s
  | 1 => match s with
    | .zero => ⟨resetQ 2 (by decide),.zero,.left⟩
    | .one => ⟨resetQ 3 (by decide),.zero,.left⟩
    | .blank => ⟨.halted .accept,.blank,.right⟩
    | _ => resetReject s
  | 2 => match s with
    | .zero | .one => ⟨resetQ 4 (by decide),s,.left⟩
    | _ => resetReject s
  | 3 => match s with
    | .zero | .one => ⟨resetQ 5 (by decide),s,.left⟩
    | _ => resetReject s
  | 4 => match s with
    | .zero | .one => ⟨resetQ 1 (by decide),.zero,.left⟩
    | _ => resetReject s
  | 5 => match s with
    | .zero | .one => ⟨resetQ 1 (by decide),.one,.left⟩
    | _ => resetReject s
  | _ => resetReject s

def resetMachine : TM 6 := ⟨resetTransition,0⟩

def backTape (L R : List Symbol) : Tape :=
  match L with
  | [] => ⟨[],.blank,R⟩
  | s::ss => ⟨ss,s,R⟩

def backAt (L R : List Symbol) : Config 6 :=
  ⟨resetQ 1 (by decide),backTape L R⟩

def resetStart (L : List Symbol) (c : Bool) : Config 6 :=
  ⟨.running resetMachine.start,⟨L,bitToSymbol c,[]⟩⟩

theorem reset_begin (L : List Symbol) (c : Bool) :
    step resetMachine (resetStart L c)=backAt L [.blank] := by
  cases L <;> cases c <;> rfl

theorem reset_row (L R : List Symbol) (a b z : Bool) :
    steps resetMachine (backAt (bitToSymbol z::bitToSymbol b::bitToSymbol a::L) R) 3 =
      backAt L (bitToSymbol z::bitToSymbol b::.zero::R) := by
  cases L <;> cases a <;> cases b <;> cases z <;> rfl

theorem reset_finish (R : List Symbol) :
    step resetMachine (backAt [] R)=⟨.halted .accept,tapeAt [.blank] R⟩ := by
  cases R <;> rfl

structure Row where
  a : Bool
  b : Bool
  z : Bool

def codeRow (r : Row) : List Symbol := [bitToSymbol r.a,bitToSymbol r.b,bitToSymbol r.z]
def newRow (r : Row) : List Symbol := [bitToSymbol r.z,bitToSymbol r.b,.zero]
def coded (rs : List Row) : List Symbol := rs.flatMap codeRow
def recoded (rs : List Row) : List Symbol := rs.flatMap newRow

theorem reset_rows (rs : List Row) (L R : List Symbol) :
    steps resetMachine (backAt ((coded rs).reverse++L) R) (3*rs.length) =
      backAt L (recoded rs++R) := by
  induction rs generalizing L R with
  | nil => simp [coded,recoded]
  | cons r rs ih =>
    simp only [coded,recoded,List.flatMap_cons,List.reverse_append,List.length_cons]
    rw [List.append_assoc,show 3*(rs.length+1)=3*rs.length+3 by omega,steps_add]
    change steps resetMachine (steps resetMachine
       (backAt ((coded rs).reverse++((codeRow r).reverse++L)) R) (3*rs.length)) 3=_
    rw [ih ((codeRow r).reverse++L) R]
    simp only [codeRow,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
      List.cons_append]
    rw [reset_row]
    simp [newRow,recoded,List.append_assoc]

def scanRows (rule : ScanRule) : List Bool → List Bool → Bool → List Row
  | a::as,b::bs,c =>
    ⟨a,b,rule.output a b c⟩::scanRows rule as bs (rule.advance a b c)
  | _,_,_=>[]

theorem scanRows_len (rule : ScanRule) (x y : List Bool) (c : Bool)
    (h : x.length=y.length) : (scanRows rule x y c).length=x.length := by
  induction x generalizing y c with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys => simp [scanRows,ih ys _ (by simpa using h)]

theorem coded_scanRows (rule : ScanRule) (x y : List Bool) (c : Bool) :
    coded (scanRows rule x y c)=filledRows rule x y c := by
  induction x generalizing y c with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      change codeRow ⟨a,b,rule.output a b c⟩ ++
        coded (scanRows rule xs ys (rule.advance a b c))=_
      rw [ih]
      rfl

theorem recoded_scanRows (rule : ScanRule) (x y : List Bool) (c : Bool) :
    recoded (scanRows rule x y c)=prepareRows (scanOutput rule x y c) y := by
  induction x generalizing y c with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys =>
      change newRow ⟨a,b,rule.output a b c⟩ ++
        recoded (scanRows rule xs ys (rule.advance a b c))=_
      rw [ih]
      rfl

theorem reset_exact (rule : ScanRule) (x y : List Bool) (h : x.length=y.length) (c : Bool) :
    steps resetMachine (resetStart (filledRows rule x y c).reverse (finalControl rule x y c))
      (3*x.length+2) =
      ⟨.halted .accept,tapeAt [.blank] (prepareRows (scanOutput rule x y c) y++[.blank])⟩ := by
  rw [show 3*x.length+2=1+3*x.length+1 by omega,steps_add,steps_add]
  simp only [steps_succ,steps_zero,reset_begin]
  have hr := reset_rows (scanRows rule x y c) [] [.blank]
  rw [scanRows_len rule x y c h,coded_scanRows,recoded_scanRows,List.append_nil] at hr
  rw [hr,reset_finish]

#print axioms reset_begin
#print axioms reset_row
#print axioms reset_finish
#print axioms reset_rows
#print axioms scanRows_len
#print axioms coded_scanRows
#print axioms recoded_scanRows
#print axioms reset_exact
end ATG.PaperIVPhysical1090
