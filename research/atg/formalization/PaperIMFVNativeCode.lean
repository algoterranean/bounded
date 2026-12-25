import PaperIIPCMDecisionTwin
import PaperIMFVStandardValue
import PaperINativeSATTape

/-! Actual two-work-tape polynomial bottom-up MFV decision machine.
Tape A is a contiguous queue of unconsumed values, ordered by
descending heap address; erased prefix is blank. Tape B records exactly
the unary header, used to count leaves and gates. All other work tapes
remain blank. The native 972 rows per state are generated and checked. -/
namespace PaperI.MFV.NativeSolver
open PaperI.Native ATG.PaperII.PCMDecisionTwin ATG.PaperII.Loader
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.PaperII.PCMRight (set_same)
open PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1500000

def Q : Nat := 17
def reject (w b : Nat) : Action := ⟨Q+1,1,w,1,b,1⟩
def actRaw (s a w b : Nat) : Action :=
  if s=0 then ⟨1,2,w,2,b,2⟩
  else if s=1 then
    if a=2 then ⟨1,2,w,1,1,2⟩
    else if a=1 then ⟨2,2,w,1,b,0⟩ else reject w b
  else if s=2 then
    if a=3 then ⟨3,0,w,1,b,1⟩ else ⟨2,2,w,1,b,1⟩
  else if s=3 then
    if b=0 then ⟨4,1,w,1,b,2⟩
    else if a=1||a=2 then ⟨3,0,a,2,b,0⟩ else reject w b
  else if s=4 then ⟨5,1,w,1,b,2⟩
  else if s=5 then
    if b=0 then ⟨16,1,w,0,b,1⟩
    else if a=1||a=2 then ⟨5+a,1,w,0,b,1⟩ else reject w b
  else if s=6||s=7 then
    if w=0 then ⟨s+2,1,w,2,b,1⟩ else ⟨s,1,w,0,b,1⟩
  else if s=8||s=9 then
    if w=1||w=2 then ⟨10+2*(s-8)+(w-1),1,0,2,b,1⟩ else reject w b
  else if 10≤s&&s<14 then
    if w=1||w=2 then
      let ans:=if s<12 then (s%2=1 || w=2) else (s%2=1 && w=2)
      ⟨if ans then 15 else 14,1,0,2,b,1⟩
    else reject w b
  else if s=14||s=15 then
    if w=0 then ⟨5,0,s-13,2,b,2⟩ else ⟨s,1,w,2,b,1⟩
  else if s=16 then ⟨if w=2 then Q else Q+1,1,w,1,b,1⟩
  else reject w b

def action (s a w b : Nat) : Action :=
  let r:=actRaw s a w b
  ⟨r.dest%(Q+2),r.inputMove%3,r.write%3,r.workMove%3,r.write2%3,r.workMove2%3⟩

def spec : Spec where
  q:=Q
  action:=action
  pos:=by decide
  legal:=by
    intro s a w b _ _ _ _
    unfold action
    refine ⟨?_,Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
    change (actRaw s a w b).dest%(Q+2)≤Q+1
    have h:=Nat.mod_lt (actRaw s a w b).dest (show 0<Q+2 from by decide)
    omega

def nativeCode : Code := code spec
def nativeWord : Bits := markedCode .decision nativeCode

theorem native_legal : Legal .decision nativeCode := code_legal spec
theorem native_parses : parseMarked .decision nativeWord=some nativeCode :=
  serialize_exact .decision nativeCode native_legal

theorem action_exact (s a w b : Nat) (hs:s<Q) (ha:a<4) (hw:w<3) (hb:b<3) :
    action s a w b=actRaw s a w b := by
  have H:∀ s : Fin 17,∀ a : Fin 4,∀ w b : Fin 3,
    let r:=actRaw s.val a.val w.val b.val
    r.dest<19∧r.inputMove<3∧r.write<3∧r.workMove<3∧r.write2<3∧r.workMove2<3 := by decide
  obtain ⟨h1,h2,h3,h4,h5,h6⟩:=H ⟨s,hs⟩ ⟨a,ha⟩ ⟨w,hw⟩ ⟨b,hb⟩
  change (actRaw s a w b).dest<Q+2 at h1
  unfold action
  simp only [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6]

theorem tick (F : Bits) (T s h k l : Nat) (A B : List Nat) (hs:s<Q)
    (hA:A.getD k 0<3) (hB:B.getD l 0<3) :
    step .decision (some nativeCode) F (cfg T s h k l A B)=
      let r:=actRaw s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
        (A.set k r.write) (B.set l r.write2) := by
  unfold nativeCode
  rw [step_live spec F T s h k l A B hs hA hB]
  change (let r:=action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
    cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove) (moveHead l r.workMove2)
      (A.set k r.write) (B.set l r.write2))=_
  rw [action_exact _ _ _ _ hs (inputSymbol_bound _ _) hA hB]

#print axioms native_legal
#print axioms native_parses
#print axioms action_exact
#print axioms tick
end
end PaperI.MFV.NativeSolver
