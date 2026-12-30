import MachineStep2438
namespace ATG.C2438
open ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVIteration ATG.BinaryPVProof PNP.TM
set_option maxHeartbeats 2000000

theorem stateNum_bound {n:Nat}(s:MachineState n):stateNum s≤n+1 := by
  cases s with
  | running q=>exact q.isLt.le.trans (Nat.le_succ n)
  | halted h=>cases h <;> simp [stateNum]

/-- Explicit formed cap for all packed configurations whose two stack
    numbers fit within B=2^capacity.size. -/
def capacityBound {n:Nat}(states:Nat)(c:Term n):Term n :=
  let b:=sh c one
  add b (mul b (add b (mul b (num (4*(states+2))))))
theorem capacityBound_exact {n:Nat}(states:Nat)(c:Term n)(x:Args n):
    evalTerm (capacityBound states c) x =
    let b:=2^(evalTerm c x).size
    b+b*(b+b*(4*(states+2))) := by
  change 2^((evalTerm c x).size*Nat.size 1)+2^((evalTerm c x).size*Nat.size 1)*
    (2^((evalTerm c x).size*Nat.size 1)+2^((evalTerm c x).size*Nat.size 1)*
      evalTerm (num (4*(states+2))) x)=_
  rw [Nat.size_one,Nat.mul_one,num_exact]

theorem packed_cap {n:Nat}(a:Config n)(cap:Nat)
    (hl:stack a.tape.left<2^cap.size)(hr:stack a.tape.right<2^cap.size):
    pack cap (enc a)≤evalTerm (capacityBound n (.var 0:Term 1)) (fun _=>cap) := by
  rw [capacityBound_exact]
  change stack a.tape.left+2^cap.size*(stack a.tape.right+2^cap.size*
    (sym a.tape.head+4*stateNum a.state))≤_
  have hh:=sym_lt a.tape.head
  have hs:=stateNum_bound a.state
  have hsr:sym a.tape.head+4*stateNum a.state≤4*(n+2):=by omega
  exact Nat.add_le_add hl.le (Nat.mul_le_mul_left _ (Nat.add_le_add hr.le (Nat.mul_le_mul_left _ hsr)))

def runInit:Code 2 := .compose (.var 1)
def runStep {n:Nat}(tm:TM n):Code 4 :=
  .compose (.app (packedStep tm) ![.var 2,.var 0])
def runBound (n:Nat):Code 3 := .compose (capacityBound n (.var 1))
def runCode {n:Nat}(tm:TM n):Code 3 := iterCode runInit (runStep tm) (runBound n)

/-- Localized version of the standard iter_eval, so only stages below
    the actual requested clock need satisfy the bound. -/
theorem iter_eval_local {n:Nat}(g:Code n)(h:Code (n+2))(b:Code (n+1))(x:Args n)(c:Nat)
    (hb:∀ d:Nat,d≤c→stage g h x d.size≤evalCode b (push d x)):
    evalCode (iterCode g h b) (push c x)=stage g h x c.size := by
  induction c using Nat.strong_induction_on with
  | h c ih=>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 x)) 0=stage g h x (Nat.size 0)
      rw [Nat.size_zero,push_tail,recValue_zero]
      · rfl
      · exact (by simpa only [Nat.size_zero,stage] using hb 0 (Nat.le_refl 0))
    · have hsize:c.size=(c/2).size+1:=by simpa [msp] using size_half c hc
      have hlt:c/2<c:=by omega
      have hh:=ih (c/2) hlt (fun d hd=>hb d (hd.trans hlt.le))
      change recValue _ _ _ _ (tail (push c x)) c=stage g h x c.size
      rw [push_tail,recValue,dif_neg hc]
      have he:recValue (evalCode g) (evalCode (stepCode h)) (evalCode (stepCode h)) (evalCode b) x (c/2)
          =stage g h x (c/2).size:=by
        simpa only [iterCode,evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      change capValue (evalCode (stepCode h) (stepArgs (stage g h x (c/2).size) (c/2) x))
        (evalCode b (push c x))=_
      rw [step_eval,←show stage g h x ((c/2).size+1)=evalCode h (stepArgs (stage g h x (c/2).size) (c/2).size x) by rfl,←hsize]
      exact capValue_eq (hb c (Nat.le_refl c))

theorem runStep_eval {n:Nat}(tm:TM n)(a j cap start:Nat):
    evalCode (runStep tm) (stepArgs a j ![cap,start])=
    evalCode (packedStep tm) ![cap,a] := by
  change evalCode (packedStep tm) (fun i=>evalTerm (![.var 2,.var 0] i) (stepArgs a j ![cap,start]))=_
  rw [ATG.BinaryPVCompare.eval_vec2]
  rfl

theorem runStage_exact {n:Nat}(tm:TM n)(a:Config n)(cap:Nat)(k:Nat)
    (safe:∀ j≤k, stack (steps tm a j).tape.left<2^cap.size∧stack (steps tm a j).tape.right<2^cap.size):
    stage runInit (runStep tm) ![cap,pack cap (enc a)] k=pack cap (enc (steps tm a k)) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have he:=ih (fun j hj=>safe j (Nat.le_succ_of_le hj))
    have hs:=safe k (Nat.le_add_right k 1)
    rw [stage,he,runStep_eval]
    exact packedStep_exact tm cap (steps tm a k) hs.1 hs.2

theorem runCode_exact {n:Nat}(tm:TM n)(a:Config n)(cap clock:Nat)
    (safe:∀ j≤clock.size, stack (steps tm a j).tape.left<2^cap.size∧stack (steps tm a j).tape.right<2^cap.size):
    evalCode (runCode tm) (push clock ![cap,pack cap (enc a)])=
    pack cap (enc (steps tm a clock.size)) := by
  have hb : ∀ d:Nat,d≤clock→stage runInit (runStep tm) ![cap,pack cap (enc a)] d.size≤
      evalCode (runBound n) (push d ![cap,pack cap (enc a)]) := by
    intro d hd
    have hsize:=Nat.size_le_size hd
    have hstage:=runStage_exact tm a cap d.size (fun j hj=>safe j (hj.trans hsize))
    rw [hstage]
    have hs:=safe d.size hsize
    have hp:=packed_cap (steps tm a d.size) cap hs.1 hs.2
    have hbound:evalCode (runBound n) (push d ![cap,pack cap (enc a)])=
        evalTerm (capacityBound n (.var 0:Term 1)) (fun _=>cap) := by
      change evalTerm (capacityBound n (.var 1)) (push d ![cap,pack cap (enc a)])=_
      rw [capacityBound_exact,capacityBound_exact]
      rfl
    rw [hbound]
    exact hp
  exact (iter_eval_local runInit (runStep tm) (runBound n) _ clock hb).trans
    (runStage_exact tm a cap clock.size safe)

#print axioms iter_eval_local
#print axioms runCode_exact

theorem stack_lt_pow (xs:List Symbol):stack xs<4^xs.length := by
  induction xs with
  | nil=>decide
  | cons a xs ih=>
    simp only [stack,List.length_cons,pow_succ]
    have ha:=sym_lt a
    omega

theorem step_tape_lengths {n:Nat}(tm:TM n)(c:Config n):
    (step tm c).tape.left.length≤c.tape.left.length+1 ∧
    (step tm c).tape.right.length≤c.tape.right.length+1 := by
  rcases c with ⟨q,⟨L,H,R⟩⟩
  cases q with
  | halted q=>simp [step]
  | running q=>
    unfold step
    cases h:(tm.transition q H).move <;>
      cases L <;> cases R <;> simp [Tape.read,h,applyMove,Tape.moveLeft,Tape.moveRight,Tape.write] <;> omega

theorem steps_tape_lengths {n:Nat}(tm:TM n)(c:Config n)(j:Nat):
    (steps tm c j).tape.left.length≤c.tape.left.length+j ∧
    (steps tm c j).tape.right.length≤c.tape.right.length+j := by
  induction j with
  | zero=>simp
  | succ j ih=>
    have hs:=step_tape_lengths tm (steps tm c j)
    simp only [steps_succ]
    omega

theorem stack_fits_capacity {n:Nat}(tm:TM n)(c:Config n)(cap clock:Nat)
    (hcap:2*(max c.tape.left.length c.tape.right.length+clock.size)≤cap.size):
    ∀ j≤clock.size, stack (steps tm c j).tape.left<2^cap.size∧stack (steps tm c j).tape.right<2^cap.size := by
  intro j hj
  have hl:=steps_tape_lengths tm c j
  have h0:(steps tm c j).tape.left.length≤max c.tape.left.length c.tape.right.length+clock.size :=
    hl.1.trans (Nat.add_le_add (Nat.le_max_left _ _) hj)
  have h1:(steps tm c j).tape.right.length≤max c.tape.left.length c.tape.right.length+clock.size :=
    hl.2.trans (Nat.add_le_add (Nat.le_max_right _ _) hj)
  constructor
  · have h:=stack_lt_pow (steps tm c j).tape.left
    have hh:4^((steps tm c j).tape.left.length)=2^(2*(steps tm c j).tape.left.length) := by rw [pow_mul];rfl
    rw [hh] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · have h:=stack_lt_pow (steps tm c j).tape.right
    have hh:4^((steps tm c j).tape.right.length)=2^(2*(steps tm c j).tape.right.length) := by rw [pow_mul];rfl
    rw [hh] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- Final state readout from a concrete formed polynomial-width simulation.
    No tape equivalence or machine correctness contract is assumed. -/
def finalState {n:Nat}(tm:TM n):Term 3 :=
  splitT (.var 1) (.app (runCode tm) (fun j=>.var j)) 0
theorem finalState_exact {n:Nat}(tm:TM n)(c:Config n)(cap clock:Nat)
    (hcap:2*(max c.tape.left.length c.tape.right.length+clock.size)≤cap.size):
    evalTerm (finalState tm) (push clock ![cap,pack cap (enc c)]) =
      stateNum (steps tm c clock.size).state := by
  have hs:=stack_fits_capacity tm c cap clock hcap
  have hrun:=runCode_exact tm c cap clock hs
  let x:Args 3:=push clock ![cap,pack cap (enc c)]
  have hsp:=congrFun (splitT_exact (.var 1) (.app (runCode tm) (fun j=>.var j)) x) 0
  change evalTerm (finalState tm) x=_
  rw [finalState,hsp]
  change unpack cap (evalCode (runCode tm) x) 0=_
  rw [hrun]
  have hf:=hs clock.size (Nat.le_refl _)
  rw [unpack_pack cap _ hf.1 hf.2 (sym_lt _)]
  rfl

#print axioms stack_fits_capacity
#print axioms finalState_exact
end ATG.C2438
