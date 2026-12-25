import PaperIIPCMDecisionCounter
import PaperIStandardSATBound

/-! Concrete one-work-tape SAT decision microcode inside the actual
972-row five-work-tape native decision machine. No verifier oracle:
three-bit tokens are read individually; each unary name stroke advances
the assignment head. Clause failure triggers little-endian binary
increment, and lexical acceptance allows the genuinely empty conjunction. -/
set_option maxHeartbeats 1000000
namespace PaperI.NativeSATCode
open PaperI.Native ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.PaperII.Loader
abbrev Act := ATG.PaperII.PCMDecisionCounter.Action

def Q : Nat := 66
def yes : Nat := Q
def no : Nat := Q+1

def base (m : Nat) : Nat := 10+7*m
def first (m b : Nat) : Nat := base m+1+b
def second (m b : Nat) : Nat := base m+3+b

def hold (s w : Nat) : Act := ⟨s,1,w,1⟩
def tokenFinish (m tok w : Nat) : Act :=
  if m<2 then
    if tok=0 then ⟨base 2,2,w,1⟩ else hold no w
  else if m<4 then
    if tok=1 then
      if m=3 then ⟨base 1,2,w,1⟩ else ⟨6,1,w,2⟩
    else if tok=2 then ⟨base (2*m),2,w,1⟩
    else if tok=3 then ⟨base (2*m+1),2,w,1⟩
    else hold no w
  else
    if tok=4 then ⟨base m,2,w,2⟩
    else if tok=5 then
      if w=0 then hold no w else
      ⟨if m≥6 || (m%2=0 && w=2) || (m%2=1 && w=1) then 8 else 7,2,w,0⟩
    else hold no w

def actionRaw (s a w : Nat) : Act :=
  if s=0 then ⟨1,2,w,2⟩
  else if s=1 then
    if a=1 || a=2 then ⟨1,2,1,2⟩
    else if a=3 then ⟨2,1,w,0⟩ else hold no w
  else if s=2 then if w=0 then hold 3 w else ⟨2,1,w,0⟩
  else if s=3 then if a=0 then ⟨base 0,2,w,1⟩ else ⟨3,0,w,1⟩
  else if s=6 then
    if w=0 then hold no w else if w=1 then ⟨2,1,2,0⟩ else ⟨6,1,1,2⟩
  else if s=7 || s=8 then
    if w=0 then hold (base (s-5)) w else ⟨s,1,w,0⟩
  else if s<10 then hold no w
  else
    let m := (s-10)/7
    let i := (s-10)%7
    if a=1 || a=2 then
      if i=0 then ⟨first m (a-1),2,w,1⟩
      else if i<3 then ⟨second m (2*(i-1)+(a-1)),2,w,1⟩
      else tokenFinish m (2*(i-3)+(a-1)) w
    else if a=3 && i=0 && m<2 then hold yes w
    else hold no w

/-- A defensive finite table clamp, inert on all the intended instructions.
It also makes the original 972-row legality certificate unconditional. -/
def action (s a w : Nat) : Act :=
  let r:=actionRaw s a w
  ⟨r.dest%(Q+2),r.inputMove%3,r.write%3,r.workMove%3⟩

def spec : ATG.PaperII.PCMDecisionCounter.Spec where
  q:=Q
  action:=action
  pos:=by decide
  legal:=by
    intro s a w _ _ _
    unfold action
    refine ⟨?_,Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
    change (actionRaw s a w).dest%(Q+2)≤Q+1
    have h := Nat.mod_lt (actionRaw s a w).dest (show 0<Q+2 from by decide)
    omega

def nativeCode : Code := code spec
def nativeWord : Bits := markedCode .decision nativeCode

theorem native_legal : Legal .decision nativeCode := code_legal spec

theorem native_parses : parseMarked .decision nativeWord=some nativeCode :=
  serialize_exact .decision nativeCode native_legal

theorem start_config (T : Nat) :
    initial .decision (some nativeCode) T =
      cfg T 0 0 0 (List.replicate (T+1) 0) := initial_cfg spec T

theorem tick (F : Bits) (T s h k : Nat) (tape : List Nat)
    (hs : s<Q) (hw : tape.getD k 0<3) :
    step .decision (some nativeCode) F (cfg T s h k tape) =
      let r:=action s (inputSymbol F h) (tape.getD k 0)
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove)
        (tape.set k r.write) := step_live spec F T s h k tape hs hw

theorem action_unclamped (s a w : Nat) (hs:s<Q) (ha:a<4) (hw:w<3) :
    action s a w=actionRaw s a w := by
  -- The state and alphabet are fixed; this kernel proof checks precisely
  -- the finite instruction table, including all malformed input cases.
  have H : ∀ (s : Fin 66) (a : Fin 4) (w : Fin 3),
      let r := actionRaw s.val a.val w.val
      r.dest<Q+2 ∧ r.inputMove<3 ∧ r.write<3 ∧ r.workMove<3 := by decide
  obtain ⟨hd,hi,hwr,hm⟩ := H ⟨s,hs⟩ ⟨a,ha⟩ ⟨w,hw⟩
  unfold action
  simp only [Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hwr,Nat.mod_eq_of_lt hm]

theorem tick_raw (F : Bits) (T s h k : Nat) (tape : List Nat)
    (hs : s<Q) (hw : tape.getD k 0<3) :
    step .decision (some nativeCode) F (cfg T s h k tape) =
      let r:=actionRaw s (inputSymbol F h) (tape.getD k 0)
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove)
        (tape.set k r.write) := by
  rw [tick _ _ _ _ _ _ hs hw,action_unclamped _ _ _ hs (inputSymbol_bound _ _) hw]

#print axioms native_legal
#print axioms native_parses
#print axioms start_config
#print axioms tick
#print axioms action_unclamped
#print axioms tick_raw
end PaperI.NativeSATCode
