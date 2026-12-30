import PaperIIPCMDecisionCounter
import PaperINativeSATToken
import PaperINativeSATTape
import PNP.Complexity.ForwardNP.Foundations

/-! Strict self-delimiting validity scanner as an actual native finite
state decision machine. In contrast with the permissive streaming
projections, the mismatched pair 10 is rejected, and EOF without 01
is rejected. There is no hidden parse-validity promise. -/
namespace ATG.PaperII.StrictSDNative2434
open PaperI.Native PCMKernelClosure PCMDecisionCounter
open PCMCutoff (iter iter_add)
open PNP.Complexity PNP.Strings
set_option maxHeartbeats 1000000

def next (s : Nat) (b : Bool) : Nat :=
  if s=1 then (if b then 3 else 2)
  else if s=2 then (if b then 4 else 1)
  else if s=3 then (if b then 1 else 5)
  else if s=4 then 4 else 5

def scan : Word → Nat → Bool
  | [],s => s==4
  | b::w,s => scan w (next s b)

theorem next_live (s : Nat) (b : Bool) : 0<next s b ∧ next s b<6 := by
  by_cases h1:s=1 <;> by_cases h2:s=2 <;> by_cases h3:s=3 <;>
    by_cases h4:s=4 <;> cases b <;> simp_all [next]

theorem scan_accept (w : Word) : scan w 4=true := by
  induction w <;> simp_all [scan,next]

theorem scan_reject (w : Word) : scan w 5=false := by
  induction w <;> simp_all [scan,next]

theorem scan_parse : ∀ w : Word, scan w 1 = (parseSD w).isSome
  | [] => rfl
  | [b] => by cases b <;> rfl
  | a::b::w => by
    cases a <;> cases b
    · simpa [scan,next,parseSD] using scan_parse w
    · simpa [scan,next,parseSD] using scan_accept w
    · simpa [scan,next,parseSD] using scan_reject w
    · simpa [scan,next,parseSD] using scan_parse w

def action (s a w : Nat) : Action :=
  if s=0 then ⟨1,2,w,1⟩
  else if a=1∨a=2 then ⟨next s (a==2),2,w,1⟩
  else if a=3∧s=4 then ⟨6,1,w,1⟩ else ⟨7,1,w,1⟩

def spec : Spec where
  q:=6
  action:=action
  pos:=by decide
  legal:=by
    intro s a w hs ha hw
    unfold action
    split
    · simp [hw]
    · split
      · change next s (a==2)≤7 ∧ 2<3 ∧ w<3 ∧ 1<3
        exact ⟨by have h:=next_live s (a==2); omega,by decide,hw,by decide⟩
      · split <;> simp [hw]

def zeroTape (T : Nat) := List.replicate (T+1) 0

def run (F : Word) (c : Config) (n : Nat) : Config :=
  iter (step .decision (some (code spec)) F) c n

theorem dataStep (pre w : Word) (b : Bool) (T s : Nat) (hs:s<6) (h0:s≠0) :
    step .decision (some (code spec)) (pre++b::w) (cfg T s (pre.length+1) 0 (zeroTape T)) =
      cfg T (next s b) (pre.length+2) 0 (zeroTape T) := by
  rw [step_live _ _ _ _ _ _ _ hs (by simp [zeroTape]),PaperI.NativeSATToken.inputSymbol_data]
  have hle:pre.length+2≤(pre++b::w).length+1:=by simp
  cases b <;> simp [spec,action,h0,bitNat,zeroTape,moveInput,moveHead,Nat.min_eq_right hle]

theorem eofStep (pre : Word) (T s : Nat) (hs:s<6) (h0:s≠0) :
    step .decision (some (code spec)) pre (cfg T s (pre.length+1) 0 (zeroTape T)) =
      cfg T (if s=4 then 6 else 7) (pre.length+1) 0 (zeroTape T) := by
  rw [step_live _ _ _ _ _ _ _ hs (by simp [zeroTape]),PaperI.NativeSATTape.input_at_end]
  simp [spec,action,h0,zeroTape,moveInput,moveHead]
  split <;> simp_all

theorem scanRun (pre w : Word) (T s : Nat) (hs:s<6) (h0:s≠0) :
    run (pre++w) (cfg T s (pre.length+1) 0 (zeroTape T)) (w.length+1) =
      cfg T (if scan w s then 6 else 7) ((pre++w).length+1) 0 (zeroTape T) := by
  induction w generalizing pre s with
  | nil =>
    simpa [run,iter,scan] using eofStep pre T s hs h0
  | cons b w ih =>
    have hnext := next_live s b
    have hstep:run (pre++b::w) (cfg T s (pre.length+1) 0 (zeroTape T)) 1=
        cfg T (next s b) (pre.length+2) 0 (zeroTape T):=by
      simpa [run,iter] using dataStep pre w b T s hs h0
    have hr:=ih (pre++[b]) (next s b) hnext.2 (by omega)
    rw [show (pre++[b])++w=pre++b::w by simp,
      show (pre++[b]).length+1=pre.length+2 by simp] at hr
    unfold run
    rw [show (b::w).length+1=1+(w.length+1) by simp;omega,iter_add]
    change run (pre++b::w) (run (pre++b::w) (cfg T s (pre.length+1) 0 (zeroTape T)) 1) (w.length+1)=_
    rw [hstep,hr]
    rfl

theorem strict_valid_rep : BRep (fun w=> (parseSD w).isSome) := by
  refine ⟨routine spec 1,fun w=>?_⟩
  let T:=(w.length+2)^2
  have hs:run w (cfg T 0 0 0 (zeroTape T)) 1=cfg T 1 1 0 (zeroTape T):=by
    unfold run
    simp only [iter]
    rw [step_live _ _ _ _ _ _ _ (by decide) (by simp [zeroTape])]
    simp [spec,action,moveInput,moveHead,zeroTape]
  have hr:=scanRun [] w T 1 (by decide) (by decide)
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hr
  rw [scan_parse] at hr
  have hrun:iter (step .decision (some (code spec)) w) (cfg T 0 0 0 (zeroTape T)) (1+(w.length+1))=
      cfg T (if (parseSD w).isSome then spec.q else spec.q+1) (w.length+1) 0 (zeroTape T):=by
    rw [iter_add]
    change run w (run w (cfg T 0 0 0 (zeroTape T)) 1) (w.length+1)=_
    rw [hs]
    exact hr
  have htT:1+(w.length+1)≤(w.length+2)^2:=by nlinarith
  exact routine_correct spec 1 w _ _ _ _ _ htT hrun

#print axioms scan_parse
#print axioms scanRun
#print axioms strict_valid_rep
end ATG.PaperII.StrictSDNative2434
