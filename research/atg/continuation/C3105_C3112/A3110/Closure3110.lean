import Affine3102
namespace A3110
open A3102 RankBoundary3036

/-- Literal finite Boolean DAG with checked topological references. -/
inductive Gate where
  | input (i : Nat)
  | con (b : Bool)
  | inv (a : Nat)
  | xorG (a b : Nat)
  | andG (a b : Nat)
  deriving Repr

def Gate.run (n x : Nat) (vs : List Bool) : Gate → Option Bool
  | .input i => if i<n then some (x.testBit i) else none
  | .con b => some b
  | .inv a => (vs[a]?).map (! ·)
  | .xorG a b => do return xor (← vs[a]?) (← vs[b]?)
  | .andG a b => do return (← vs[a]?) && (← vs[b]?)

def runGates (n x : Nat) : List Gate → List Bool → Option (List Bool)
  | [], vs => some vs
  | g::gs,vs => do runGates n x gs (vs++[← g.run n x vs])

def packBits : List Bool → Nat
  | []=>0
  | b::bs=>b.toNat+2*packBits bs

structure Circuit where
  n : Nat
  gates : List Gate
  output : List Nat

def Circuit.run (C : Circuit) (x : Nat) : Option Nat := do
  if C.output.length != C.n then none else
  let vs ← runGates C.n x C.gates []
  let out ← C.output.mapM (fun j=>vs[j]?)
  return packBits out

/-- Transactions may leave the coset internally, but each constituent
    circuit is fully evaluated on the candidate input, not assumed linear. -/
def runTxn : List Circuit → Nat → Option Nat
  | [],x=>some x
  | c::cs,x=>do runTxn cs (← c.run x)

def masks (off : Nat) (bs : List Nat) : List Nat :=
  (span bs).map (fun y=>y ^^^ off)

theorem masks_iff (off : Nat) (bs : List Nat) (x : Nat) :
    x∈masks off bs ↔ InCoset off bs x := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp h
    unfold InCoset
    rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  · intro hx
    apply List.mem_map.mpr
    exact ⟨x ^^^ off,hx,by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]⟩

def txnGuard (off : Nat) (bs : List Nat) (cs : List Circuit) : Bool :=
  (masks off bs).all fun x =>
    match runTxn cs x with
    | none => false
    | some y => (masks off bs).contains y

theorem txn_guard_iff (off : Nat) (bs : List Nat) (cs : List Circuit) :
    txnGuard off bs cs = true ↔
      ∀ x, InCoset off bs x → ∃ y, runTxn cs x=some y ∧ InCoset off bs y := by
  unfold txnGuard
  rw [List.all_eq_true]
  constructor
  · intro h x hx
    have hv:=h x ((masks_iff _ _ _).mpr hx)
    cases he:runTxn cs x with
    | none=>simp [he] at hv
    | some y=>
      refine ⟨y,rfl,(masks_iff _ _ _).mp ?_⟩
      simpa [he] using hv
  · intro h x hx
    obtain ⟨y,hy,hmem⟩:=h x ((masks_iff _ _ _).mp hx)
    simp [hy,(masks_iff _ _ _).mpr hmem]

def firstBad (off : Nat) (bs : List Nat) (cs : List Circuit) : Option Nat :=
  (masks off bs).find? fun x =>
    match runTxn cs x with
    | none=>true
    | some y=> !(masks off bs).contains y

theorem first_bad_exact (off : Nat) (bs : List Nat) (cs : List Circuit) (x : Nat)
    (h : firstBad off bs cs=some x) :
    InCoset off bs x ∧ ¬∃ y,runTxn cs x=some y ∧ InCoset off bs y := by
  constructor
  · exact (masks_iff _ _ _).mp (List.mem_of_find?_eq_some h)
  · have hb := List.find?_some h
    intro he
    obtain ⟨y,hy,hc⟩:=he
    change (match runTxn cs x with
      | none=>true
      | some z=> !(masks off bs).contains z)=true at hb
    simp [hy,(masks_iff _ _ _).mpr hc] at hb

theorem guard_reject_produces_bad (off : Nat) (bs : List Nat) (cs : List Circuit)
    (h : txnGuard off bs cs=false) : (firstBad off bs cs).isSome=true := by
  unfold txnGuard at h
  obtain ⟨x,hx,hbad⟩:=List.all_eq_false.mp h
  cases he : firstBad off bs cs with
  | none =>
    unfold firstBad at he
    have hnot := List.find?_eq_none.mp he x hx
    cases ht : runTxn cs x <;> simp_all
  | some x=>rfl

theorem mask_count (off : Nat) (bs : List Nat) :
    (masks off bs).length=2^bs.length := by simp [masks,span_length]

def runSchedule : List (List Circuit) → Nat → Option Nat
  | [],x=>some x
  | t::ts,x=>do runSchedule ts (← runTxn t x)

theorem checked_schedule (off : Nat) (bs : List Nat) (ts : List (List Circuit))
    (hguard : ∀ t∈ts, txnGuard off bs t=true) (x : Nat)
    (hx : InCoset off bs x) :
    ∃ y, runSchedule ts x=some y ∧ InCoset off bs y := by
  induction ts generalizing x with
  | nil=>exact ⟨x,rfl,hx⟩
  | cons t ts ih =>
    obtain ⟨z,hz,hcz⟩:=(txn_guard_iff off bs t).mp (hguard t (by simp)) x hx
    obtain ⟨y,hy,hcy⟩:=ih (fun t ht=>hguard t (by simp [ht])) z hcz
    exact ⟨y,by simp [runSchedule,hz,hy],hcy⟩

/-- A genuinely nonlinear map acts on the two low bits, but flips high bit.
    Another transaction step restores high bit. Neither guard accepts alone. -/
def nonlinearToggle : Circuit :=
  ⟨3,[.input 0,.input 1,.input 2,.andG 0 1,.xorG 0 1,.inv 2],[3,4,5]⟩
def toggle : Circuit := ⟨3,[.input 0,.input 1,.input 2,.inv 2],[0,1,3]⟩

theorem nonlinear_block : txnGuard 0 [1,2] [nonlinearToggle,toggle]=true ∧
    txnGuard 0 [1,2] [nonlinearToggle]=false ∧
    txnGuard 0 [1,2] [toggle]=false := by decide

theorem nonlinear_block_not_affine :
    (runTxn [nonlinearToggle,toggle] 0).getD 0 ^^^
    (runTxn [nonlinearToggle,toggle] 1).getD 0 ^^^
    (runTxn [nonlinearToggle,toggle] 2).getD 0 ^^^
    (runTxn [nonlinearToggle,toggle] 3).getD 0 ≠ 0 := by decide

theorem malformed_block_rejected :
    txnGuard 0 [1] [⟨1,[.inv 0],[0]⟩]=false := by decide

#print axioms masks_iff
#print axioms txn_guard_iff
#print axioms checked_schedule
#print axioms first_bad_exact
#print axioms guard_reject_produces_bad
#print axioms mask_count
#print axioms nonlinear_block
#print axioms nonlinear_block_not_affine
#print axioms malformed_block_rejected
end A3110
