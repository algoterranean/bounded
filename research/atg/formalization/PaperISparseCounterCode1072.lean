import PaperISparseEnumeration1072
import PaperIIPCMCounter
import PaperINativeSATInit

/-! Actual Rev941 sparse prefix decider A_J for b=[false].
A fixed sixteen-bit prefix handles all short lengths, then initializes
binary 16 on one genuine work tape. Variable-length increment, rewind
and the bounded final zero-run label chain use the real native rows. -/
namespace PaperI.SparseCounterCode1072
open PaperI.Native PaperI.SparseEnumeration1072
open ATG.PaperII.Loader ATG.PaperII.PCMCounter
open PaperI.NativeSATTape
noncomputable section
set_option maxHeartbeats 1200000

def scanState:Nat:=25
def carryState:Nat:=26
def rewindState:Nat:=27
def checkBase (J:Nat):Nat:=J+33
def q (J:Nat):Nat:=2*J+36
def termState (J:Nat)(v:Bool):Nat:=if v then q J else q J+1
def reject (J w:Nat):Action:=⟨q J+1,1,w,1,0⟩
def acceptFor (s J m:Nat)(w:Nat):Action:=
  ⟨termState J (D s (List.replicate m false)),1,w,1,0⟩

def rawAction (s J st i w:Nat):Action:=
  if st=0 then ⟨1,2,w,1,0⟩ else
  if st≤16 then
    if i=3 then acceptFor s J (st-1) w
    else if i=1 then ⟨st+1,2,w,1,0⟩ else reject J w
  else if st=17 then ⟨18,1,w,2,0⟩
  else if st<22 then ⟨st+1,1,1,2,0⟩
  else if st=22 then ⟨24,1,2,0,0⟩
  else if st=24 then if w=0 then ⟨scanState,1,0,2,0⟩ else ⟨24,1,w,0,0⟩
  else if st=scanState then
    if i=3 then ⟨30,1,w,1,0⟩
    else if i=1 then
      if w=2 then ⟨carryState,1,1,2,0⟩ else ⟨rewindState,1,2,0,0⟩
    else reject J w
  else if st=carryState then
    if w=2 then ⟨carryState,1,1,2,0⟩ else ⟨rewindState,1,2,0,0⟩
  else if st=rewindState then
    if w=0 then ⟨scanState,2,w,2,0⟩ else ⟨rewindState,1,w,0,0⟩
  else if 30≤st∧st<checkBase J then
    if w=1 then
      if st+1<checkBase J then ⟨st+1,1,w,2,0⟩ else reject J w
    else if w=2 then ⟨checkBase J+(st-30),1,w,2,0⟩
    else reject J w
  else if checkBase J≤st∧st<q J then
    let k:=st-checkBase J
    if w=0∧3≤k then
      ⟨termState J (D s (sparseWord (k-2))),1,w,1,0⟩
    else reject J w
  else reject J w

def capAction (J:Nat)(a:Action):Action:=
  ⟨min a.dest (q J+1),min a.inputMove 2,min a.write 2,min a.workMove 2,min a.out 2⟩
def spec (s J:Nat):Spec where
  q:=q J
  action:=fun st i w=>capAction J (rawAction s J st i w)
  pos:=by unfold q;omega
  legal:=by
    intros
    simp only [capAction]
    exact ⟨Nat.min_le_right _ _,Nat.lt_succ_of_le (Nat.min_le_right _ _),Nat.lt_succ_of_le (Nat.min_le_right _ _),Nat.lt_succ_of_le (Nat.min_le_right _ _),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def nativeCode (s J:Nat):Code:=code (spec s J)
def marked (s J:Nat):Bits:=markedCode .search (nativeCode s J)

theorem code_valid (s J:Nat):Legal .search (nativeCode s J):=code_legal _
theorem marked_valid (s J:Nat):parseMarked .search (marked s J)=some (nativeCode s J):=
  serialize_exact _ _ (code_valid _ _)

theorem marked_size (s J:Nat):(marked s J).length=(q J)+1+36*(q J)*rowWidth .search (q J)+1:=by
  rw [marked,serialize_length _ _ (code_valid _ _)]
  change _=_
  simp [nativeCode,code,spec,search_scans,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  omega

theorem cap_exact (J:Nat)(a:Action)(hd:a.dest≤q J+1)(hi:a.inputMove≤2)(hw:a.write≤2)(hm:a.workMove≤2)(ho:a.out≤2):
    capAction J a=a:=by cases a;simp [capAction,Nat.min_eq_left,hd,hi,hw,hm,ho]

theorem scan_zero (s J w:Nat)(hw:w<3):
    (spec s J).action scanState 1 w=if w=2 then ⟨carryState,1,1,2,0⟩ else ⟨rewindState,1,2,0,0⟩:=by
  unfold spec
  simp only [rawAction,scanState,show ¬(25:Nat)=0 by decide,show ¬(25:Nat)≤16 by decide,
    show ¬(25:Nat)=17 by decide,show ¬(25:Nat)<22 by decide,show ¬(25:Nat)=22 by decide,
    show ¬(25:Nat)=24 by decide,if_false,if_true,show ¬(1:Nat)=3 by decide]
  split <;>simp [capAction,carryState,rewindState,q] <;> omega

theorem carry_action (s J i w:Nat)(hw:w<3):
    (spec s J).action carryState i w=if w=2 then ⟨carryState,1,1,2,0⟩ else ⟨rewindState,1,2,0,0⟩:=by
  unfold spec
  simp [rawAction,carryState,scanState,rewindState,capAction,q]
  split <;>simp <;> omega

theorem rewind_action (s J i w:Nat)(hw:w<3):
    (spec s J).action rewindState i w=if w=0 then ⟨scanState,2,w,2,0⟩ else ⟨rewindState,1,w,0,0⟩:=by
  unfold spec
  simp [rawAction,carryState,scanState,rewindState,capAction,q]
  split <;>simp_all <;>omega

theorem tick (s J:Nat)(F:Bits)(T st h k:Nat)(a:Bits)(hs:st<q J):
    step .search (some (nativeCode s J)) F (cfg T st h k (tapeWord T a) [])=
      let r:=(spec s J).action st (inputSymbol F h) ((tapeWord T a).getD k 0)
      cfg T r.dest (moveInput F.length h r.inputMove) (moveHead k r.workMove)
        ((tapeWord T a).set k r.write) (appendAction .search r.out) :=by
  exact step_live (spec s J) F T st h k (tapeWord T a) [] hs (tape_good _ _ _)

#print axioms code_valid
#print axioms marked_valid
#print axioms marked_size
#print axioms cap_exact
#print axioms scan_zero
#print axioms carry_action
#print axioms rewind_action
#print axioms tick
end
end PaperI.SparseCounterCode1072
