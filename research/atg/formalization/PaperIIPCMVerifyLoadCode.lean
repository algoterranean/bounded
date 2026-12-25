import PaperIIPCMVerifyClauseRun
import PaperINativeSATInit
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyLoadCode
open PaperI.Native PaperI.NativeSATTape
open PCMDecisionTwin
open PCMCutoff (iter iter_add)
open PCMRight (tape tape_read tape_init tape_push set_same)
open PCMVerifyMonitor (markerTape marker_read)
open PCMClockSplice (Good read_good zeroTape zero_good)

/-! Actual two-work assignment loader. The input is the genuine
ordinary pair wire 1^|a| 0 a F, where F is the marker-stripped formula.
No virtual input, third work tape, or hidden pointer is needed. During
header scan the second work tape holds a unary counter with origin 2.
It counts down while the first work tape loads literal assignment bits.
The second tape is cleared rightward, its last assignment cell marked,
then both true work heads rewind together to blank first-tape origin. -/
def q : Nat := 6

def action (s a w v : Nat) : Action :=
  if s=0 then ⟨1,2,w,2,2,2⟩
  else if s=1 then
    if a=2 then ⟨1,2,w,1,1,2⟩
    else if a=1 then ⟨2,2,w,1,v,0⟩
    else ⟨q+1,1,w,1,v,1⟩
  else if s=2 then
    if v=2 then ⟨3,1,w,1,0,2⟩
    else if v=1 ∧ (a=1∨a=2) then ⟨2,2,a,2,v,0⟩
    else ⟨q+1,1,w,1,v,1⟩
  else if s=3 then
    if v=1 then ⟨3,1,w,1,0,2⟩
    else if v=0 then ⟨4,1,w,0,v,0⟩
    else ⟨q+1,1,w,1,v,1⟩
  else if s=4 then ⟨5,1,w,1,1,1⟩
  else if w=0 then ⟨q,1,w,1,v,1⟩
  else ⟨5,1,w,0,v,0⟩

def spec : Spec where
  q:=q
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    have hS:s=0∨s=1∨s=2∨s=3∨s=4∨s=5:=by change s<6 at hs;omega
    have hA:a=0∨a=1∨a=2∨a=3:=by omega
    have hW:w=0∨w=1∨w=2:=by omega
    have hV:v=0∨v=1∨v=2:=by omega
    rcases hS with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hA with rfl|rfl|rfl|rfl <;> rcases hW with rfl|rfl|rfl <;> rcases hV with rfl|rfl|rfl <;> decide

def wire (a F : Bits) : Bits := List.replicate a.length true++[false]++a++F

theorem wire_pair (a F : Bits) : wire a F=PCMKernelClosure.pairRaw a F := by
  rw [PCMPairFull.pair_raw];rfl

theorem wire_len (a F : Bits) : (wire a F).length=2*a.length+1+F.length := by simp [wire];omega

def run (F : Bits) (c : Config) (n : Nat) : Config :=
  iter (step .decision (some (code spec)) F) c n

theorem run_add (F : Bits) (c : Config) (m n : Nat) :
    run F c (m+n)=run F (run F c m) n := by unfold run;exact iter_add _ _ _ _

theorem rawStep (F : Bits) (T s h k l : Nat) (A B : List Nat) (hs:s<6)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    let r:=action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
    step .decision (some (code spec)) F (cfg T s h k l A B)=
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (A.set k r.write) (B.set l r.write2) :=
  step_live _ _ _ _ _ _ _ _ _ hs hw hv

theorem tapeWord_empty (T : Nat) : tapeWord T []=zeroTape T := by simp [tapeWord,zeroTape,List.replicate_succ]

theorem tape_set_bit (T : Nat) (a : Bits) (b : Bool) (h:a.length<T) :
    (tapeWord T a).set (a.length+1) (digit b)=tapeWord T (a++[b]) := by
  unfold tapeWord
  simp only [List.set_cons_succ,List.map_append,List.map_cons,List.map_nil,List.length_append,List.length_singleton]
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self]
  have he:T-a.length=(T-(a.length+1))+1:=by omega
  rw [he,List.replicate_succ,List.set_cons_zero,List.append_assoc]
  rfl

def cleared (T n r : Nat) : List Nat :=
  (List.range (T+1)).map fun j=>if j<r then 0 else if j=0 then 2 else if j≤n then 1 else 0

theorem clear_zero (T n : Nat) : cleared T n 0=tape T n := by simp [cleared,tape]

theorem clear_read (T n r j : Nat) (hj:j≤T) :
    (cleared T n r).getD j 0=(if j<r then 0 else if j=0 then 2 else if j≤n then 1 else 0) := by
  simp [cleared,List.getD_eq_getElem?_getD,List.getElem?_range (by omega : j<T+1)]

theorem clear_step (T n r : Nat) (hr:r≤T) :
    (cleared T n r).set r 0=cleared T n (r+1) := by
  apply List.ext_getElem
  · simp [cleared]
  · intro i h1 h2
    have hi:i<T+1:=by simpa [cleared] using h2
    by_cases he:i=r
    · subst i;simp [cleared]
    · simp [cleared,show r≠i by omega,show (i<r)↔i<r+1 by omega]

theorem clear_all (T n : Nat) (hn:n<T) : cleared T n (n+1)=zeroTape T := by
  apply List.ext_getElem
  · simp [cleared,zeroTape]
  · intro i h1 h2
    have hi:i<T+1:=by simpa [zeroTape] using h2
    by_cases h:i≤n
    · simp [cleared,zeroTape,show i<n+1 by omega]
    · simp [cleared,zeroTape,show ¬i<n+1 by omega,show i≠0 by omega,h]

theorem marker_set (T n : Nat) (hn:n≤T) :
    (zeroTape T).set n 1=markerTape T n := by
  apply List.ext_getElem
  · simp [zeroTape,markerTape]
  · intro i h1 h2
    by_cases he:i=n
    · subst i;simp [markerTape,zeroTape]
    · simp [markerTape,zeroTape,show n≠i by omega,he]

#print axioms rawStep
#print axioms tape_set_bit
#print axioms clear_step
#print axioms clear_all
#print axioms marker_set
end ATG.PaperII.PCMVerifyLoadCode
