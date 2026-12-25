import PaperIMFVStandardValue

/-! Semantic bottom-up queue invariant used by the real two-tape
machine. Descending heap values are contiguous, the two oldest entries
are exactly children of the next parent, and the new parent is appended.
This proof is independent of physical execution and its time bound. -/
namespace PaperI.MFV
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1600000

def descendingValues (a : Nat) (F : Bits) (top : Nat) : Nat→Bits
  | 0=>[]
  | n+1=>heapValue a F top::descendingValues a F (top-1) n

theorem descendingValues_length (a : Nat) (F : Bits) (top n : Nat) :
    (descendingValues a F top n).length=n := by
  induction n generalizing top with
  | zero=>rfl
  | succ n ih=>simp [descendingValues,ih]

theorem descendingValues_snoc (a : Nat) (F : Bits) (top n : Nat) :
    descendingValues a F top (n+1)=descendingValues a F top n++[heapValue a F (top-n)] := by
  induction n generalizing top with
  | zero=>simp [descendingValues]
  | succ n ih=>
    change heapValue a F top::descendingValues a F (top-1) (n+1)=
      (heapValue a F top::descendingValues a F (top-1) n)++[heapValue a F (top-(n+1))]
    rw [ih]
    simp [show top-1-n=top-(n+1) by omega]

def gateQueue (a : Nat) (F : Bits) (v : Nat) : Bits :=
  descendingValues a F (2*v+1) (v+1)

def evalQueueStep (label : Bool) : Bits→Bits
  | x::y::rest=>rest++[if label then x&&y else x||y]
  | _=>[]

theorem gateQueue_step (a : Nat) (F : Bits) (v : Nat) (hv:0<v) (hva:v<a) :
    evalQueueStep (F.getD (a+1+v) false) (gateQueue a F v)=gateQueue a F (v-1) := by
  have h1:2*v+1-1=2*v := by omega
  have h2:2*v-1=2*(v-1)+1 := by omega
  have h3:v+1=(v-1)+1+1 := by omega
  unfold gateQueue
  rw [h3,descendingValues, h1,descendingValues]
  unfold evalQueueStep
  rw [h2,show v-1+1=(v-1)+1 by rfl,descendingValues_snoc]
  have he:2*(v-1)+1-(v-1)=v := by omega
  rw [he,heapValue_gate _ _ _ hv hva]
  congr 1
  cases F.getD (a+1+v) false <;> simp [Bool.and_comm,Bool.or_comm]

theorem gateQueue_length (a : Nat) (F : Bits) (v : Nat) : (gateQueue a F v).length=v+1 :=
  descendingValues_length _ _ _ _

theorem gateQueue_root (a : Nat) (F : Bits) : gateQueue a F 0=[heapValue a F 1] := rfl

def inputLeavesReverse (a : Nat) (F : Bits) : Bits :=
  (List.range a).map (fun i=>F.getD (3*a-i) false)

theorem descendingLeaves_exact (a : Nat) (F : Bits) (j n : Nat) (ha:0<a) (hn:n≤j+1) :
    descendingValues a F (a+j) n=
      (List.range n).map (fun i=>F.getD (2*a+1+j-i) false) := by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    rw [descendingValues,heapValue_leaf _ _ _ ha,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Function.comp_def,Nat.add_zero,Nat.sub_zero]
    by_cases hn0:n=0
    · subst n;rfl
    · have hj:0<j := by omega
      have hEq:a+j-1=a+(j-1) := by omega
      rw [hEq,ih (j-1) (by omega)]
      congr 1
      apply List.map_congr_left
      intro i hi
      have H:i<n := List.mem_range.mp hi
      congr 1
      omega

theorem gateQueue_initial (a : Nat) (F : Bits) (ha:0<a) :
    gateQueue a F (a-1)=inputLeavesReverse a F := by
  have h1:2*(a-1)+1=a+(a-1) := by omega
  have h2:a-1+1=a := by omega
  unfold gateQueue inputLeavesReverse
  rw [h1,h2,descendingLeaves_exact _ _ _ _ ha (by omega)]
  congr 1
  funext i
  congr 1;omega

def runQueue (a : Nat) (F : Bits) : Nat→Bits→Bits
  | 0,xs=>xs
  | v+1,xs=>runQueue a F v (evalQueueStep (F.getD (a+1+(v+1)) false) xs)

theorem runQueue_correct (a : Nat) (F : Bits) (v : Nat) (hv:v<a) :
    runQueue a F v (gateQueue a F v)=[heapValue a F 1] := by
  induction v with
  | zero=>rfl
  | succ v ih=>
    rw [runQueue,gateQueue_step _ _ _ (by omega) hv]
    exact ih (by omega)

theorem bottomUp_correct (a : Nat) (F : Bits) (ha:0<a) :
    runQueue a F (a-1) (inputLeavesReverse a F)=[heapValue a F 1] := by
  rw [←gateQueue_initial _ _ ha,runQueue_correct _ _ _ (by omega)]

#print axioms descendingValues_length
#print axioms descendingValues_snoc
#print axioms gateQueue_step
#print axioms gateQueue_length
#print axioms gateQueue_root
#print axioms descendingLeaves_exact
#print axioms gateQueue_initial
#print axioms runQueue_correct
#print axioms bottomUp_correct
end
end PaperI.MFV
