import PaperIConventionalNative
import PNP.TM.SegmentScan
import PNP.Intuitionistic.BlockMachine
import Mathlib.Data.Fintype.Card

/-! A concrete finite-state reader of six-track columns on the actual
PNP single tape (one input track, five native work tracks). Each track
cell occupies exactly two physical symbols: a 0/1 head flag, and a
four-valued payload. Payload may be any of the actual four tape symbols.
There is no interpretation of payload blank/mark as a boundary. -/
namespace PaperI.ConventionalTrack
open PNP.TM PNP.TM.SegmentScan
open PNP.Intuitionistic.SATArithmetic.BlockMachine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

abbrev Mem := Fin 6 → Fin 4
abbrev ReadState := Mem × Fin 6 × Fin 4

def packRead : ReadState ≃ Fin (Fintype.card ReadState) := Fintype.equivFin _
def readState (m : Mem) (j : Fin 6) (p : Fin 4) := packRead (m,j,p)
def advance (j : Fin 6) : Fin 6 := ⟨(j.val+1)%6,Nat.mod_lt _ (by decide)⟩
def store (m : Mem) (j : Fin 6) (x : Fin 4) : Mem := fun k=>if k=j then x else m k

def readAction (m : Mem) (j : Fin 6) (phase : Fin 4) (s : Symbol) :
    Transition (Fintype.card ReadState) :=
  if phase=0 then
    match s with
    | .zero => ⟨.running (readState m j 1),s,.right⟩
    | .one => ⟨.running (readState m j 2),s,.right⟩
    | .mark => if j=0 then ⟨.running (readState m j 3),s,.stay⟩ else ⟨.halted .reject,s,.stay⟩
    | .blank => ⟨.halted .reject,s,.stay⟩
  else if phase=1 ∨ phase=2 then
    ⟨.running (readState (if phase=2 then store m j (symbolCode s) else m) (advance j) 0),s,.right⟩
  else ⟨.halted .accept,s,.stay⟩

def readMachine : TM (Fintype.card ReadState) where
  start := readState (fun _=>0) 0 0
  transition q s := let (m,j,p):=packRead.symm q;readAction m j p s

theorem read_transition (m : Mem) (j : Fin 6) (p : Fin 4) (s : Symbol) :
    readMachine.transition (readState m j p) s=readAction m j p s := by
  simp [readMachine,readState]

structure Slot where
  flag : Bool
  value : Fin 4

def slotSymbols (x : Slot) : List Symbol := [bitToSymbol x.flag,symbolOfCode x.value]
def readSlot (m : Mem) (j : Fin 6) (x : Slot) : Mem :=
  if x.flag then store m j x.value else m

theorem code_ofCode (s : Fin 4) : symbolCode (symbolOfCode s)=s := by
  fin_cases s <;> decide

theorem read_pair (m : Mem) (j : Fin 6) (x : Slot) (left rest : List Symbol) :
    steps readMachine ⟨.running (readState m j 0),fromRight left (slotSymbols x++rest)⟩ 2 =
    ⟨.running (readState (readSlot m j x) (advance j) 0),
      fromRight ((slotSymbols x).reverse++left) rest⟩ := by
  obtain ⟨b,v⟩:=x
  cases b
  · have h0:=step_right readMachine (readState m j 0) .zero .zero
      (.running (readState m j 1)) left (symbolOfCode v::rest) (by rw [read_transition];simp [readAction])
    have h1:=step_right readMachine (readState m j 1) (symbolOfCode v) (symbolOfCode v)
      (.running (readState m (advance j) 0)) (.zero::left) rest
      (by rw [read_transition];simp [readAction])
    rw [show 2=1+1 by decide,steps_add]
    change PNP.TM.step readMachine (PNP.TM.step readMachine _) = _
    rw [show slotSymbols ⟨false,v⟩++rest=.zero::symbolOfCode v::rest by rfl]
    simp only [steps]
    rw [h0]
    rw [h1]
    rfl
  · have h0:=step_right readMachine (readState m j 0) .one .one
      (.running (readState m j 2)) left (symbolOfCode v::rest) (by rw [read_transition];simp [readAction])
    have h1:=step_right readMachine (readState m j 2) (symbolOfCode v) (symbolOfCode v)
      (.running (readState (store m j v) (advance j) 0)) (.one::left) rest
      (by rw [read_transition];simp [readAction,code_ofCode])
    rw [show 2=1+1 by decide,steps_add]
    change PNP.TM.step readMachine (PNP.TM.step readMachine _) = _
    rw [show slotSymbols ⟨true,v⟩++rest=.one::symbolOfCode v::rest by rfl]
    simp only [steps]
    rw [h0]
    rw [h1]
    rfl

theorem readSlot_coord (m : Mem) (j k : Fin 6) (x : Slot) :
    readSlot m j x k=if k=j ∧ x.flag=true then x.value else m k := by
  cases h:x.flag <;> by_cases he:k=j <;> simp [readSlot,store,h,he]

theorem chain {M : TM n} {a b c : PNP.TM.Config n} {i j : Nat}
    (h : steps M a i=b) (g : steps M b j=c) : steps M a (i+j)=c := by
  rw [steps_add,h,g]

abbrev Column := Fin 6 → Slot
def columnSymbols (B : Column) : List Symbol :=
  slotSymbols (B 0)++slotSymbols (B 1)++slotSymbols (B 2)++
  slotSymbols (B 3)++slotSymbols (B 4)++slotSymbols (B 5)
def readColumn (m : Mem) (B : Column) : Mem :=
  fun j=>if (B j).flag then (B j).value else m j

theorem column_length (B : Column) : (columnSymbols B).length=12 := by
  simp [columnSymbols,slotSymbols]

theorem read_column (m : Mem) (B : Column) (left rest : List Symbol) :
    steps readMachine ⟨.running (readState m 0 0),fromRight left (columnSymbols B++rest)⟩ 12 =
      ⟨.running (readState (readColumn m B) 0 0),fromRight ((columnSymbols B).reverse++left) rest⟩ := by
  let m1:=readSlot m 0 (B 0)
  let m2:=readSlot m1 1 (B 1)
  let m3:=readSlot m2 2 (B 2)
  let m4:=readSlot m3 3 (B 3)
  let m5:=readSlot m4 4 (B 4)
  let m6:=readSlot m5 5 (B 5)
  have hm:m6=readColumn m B:=by
    funext j
    fin_cases j <;> simp [m6,m5,m4,m3,m2,m1,readSlot_coord,readColumn]
  have h0:=read_pair m 0 (B 0) left
    (slotSymbols (B 1)++(slotSymbols (B 2)++(slotSymbols (B 3)++(slotSymbols (B 4)++(slotSymbols (B 5)++rest)))))
  have h1:=read_pair m1 1 (B 1) ((slotSymbols (B 0)).reverse++left)
    (slotSymbols (B 2)++(slotSymbols (B 3)++(slotSymbols (B 4)++(slotSymbols (B 5)++rest))))
  have h2:=read_pair m2 2 (B 2) ((slotSymbols (B 1)).reverse++((slotSymbols (B 0)).reverse++left))
    (slotSymbols (B 3)++(slotSymbols (B 4)++(slotSymbols (B 5)++rest)))
  have h3:=read_pair m3 3 (B 3) ((slotSymbols (B 2)).reverse++((slotSymbols (B 1)).reverse++((slotSymbols (B 0)).reverse++left)))
    (slotSymbols (B 4)++(slotSymbols (B 5)++rest))
  have h4:=read_pair m4 4 (B 4) ((slotSymbols (B 3)).reverse++((slotSymbols (B 2)).reverse++((slotSymbols (B 1)).reverse++((slotSymbols (B 0)).reverse++left))))
    (slotSymbols (B 5)++rest)
  have h5:=read_pair m5 5 (B 5) ((slotSymbols (B 4)).reverse++((slotSymbols (B 3)).reverse++((slotSymbols (B 2)).reverse++((slotSymbols (B 1)).reverse++((slotSymbols (B 0)).reverse++left))))) rest
  have e0 : advance (0:Fin 6)=1 := by decide
  have e1 : advance (1:Fin 6)=2 := by decide
  have e2 : advance (2:Fin 6)=3 := by decide
  have e3 : advance (3:Fin 6)=4 := by decide
  have e4 : advance (4:Fin 6)=5 := by decide
  have e5 : advance (5:Fin 6)=0 := by decide
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  have hh:=chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5
  change steps readMachine _ 12=_ at hh
  have hm' : readSlot m5 5 (B 5)=readColumn m B := hm
  rw [hm'] at hh
  simpa only [columnSymbols,List.append_assoc,List.reverse_append] using hh

def gridSymbols (cols : List Column) : List Symbol := (cols.map columnSymbols).flatten
def readGrid (m : Mem) (cols : List Column) : Mem := cols.foldl readColumn m

theorem grid_length (cols : List Column) : (gridSymbols cols).length=12*cols.length := by
  induction cols with
  | nil=>rfl
  | cons B cols ih=>simp [gridSymbols,column_length,Nat.mul_add,Nat.add_comm,List.flatten_cons] at *;omega

theorem read_grid (cols : List Column) (m : Mem) (left rest : List Symbol) :
    steps readMachine ⟨.running (readState m 0 0),fromRight left (gridSymbols cols++rest)⟩ (12*cols.length) =
      ⟨.running (readState (readGrid m cols) 0 0),fromRight ((gridSymbols cols).reverse++left) rest⟩ := by
  induction cols generalizing m left with
  | nil=>rfl
  | cons B cols ih=>
    rw [show 12*(B::cols).length=12+12*cols.length by simp;omega,steps_add]
    change steps readMachine (steps readMachine ⟨.running (readState m 0 0),
      fromRight left ((columnSymbols B++gridSymbols cols)++rest)⟩ 12) _=_
    rw [List.append_assoc,read_column]
    rw [ih]
    simp [gridSymbols,readGrid,List.reverse_append,List.append_assoc]

theorem read_boundary (m : Mem) (left rest : List Symbol) :
    step readMachine ⟨.running (readState m 0 0),fromRight left (.mark::rest)⟩ =
      ⟨.running (readState m 0 3),fromRight left (.mark::rest)⟩ := by
  simp [step,fromRight,Tape.read,Tape.write,applyMove,read_transition,readAction]

#print axioms read_transition
#print axioms code_ofCode
#print axioms read_pair
#print axioms column_length
#print axioms read_column
#print axioms grid_length
#print axioms read_grid
#print axioms read_boundary
end
end PaperI.ConventionalTrack
