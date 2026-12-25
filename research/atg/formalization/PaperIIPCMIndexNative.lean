import PaperIIPCMCertFront1057
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMIndexNative
open PaperI.Native PCMKernelClosure PCMSearchTwin
open PCMRight (tape tape_read tape_init tape_push tape_pop set_same)
open PCMListNative (top_read data_read good_read)
open PCMClockSplice (zeroTape)
open PCMCutoff (iter iter_add)

/-! Actual two-work indexed frame reader. Raw input is 1^i 0 w.
The second tape is initialized to literal unary i. It is popped once
per skipped complete field, never for a guessed header. The first tape
counts literal field header and is popped once per genuine payload bit.
Only the field whose second counter has reached its marked origin can
emit payload; EOF/selected-field completion append the physical marker.
A separate actual list grammar guard handles malformed lists. -/
def q : Nat := 4
def action (s a w v : Nat) : Action :=
  if s=0 then ⟨1,2,2,2,2,2,0⟩
  else if s=1 then
    if a=2 then ⟨1,2,w,1,1,2,0⟩
    else if a=1 then ⟨2,2,w,1,v,0,0⟩
    else ⟨q,1,w,1,v,1,2⟩
  else if s=2 then
    if a=2 then ⟨2,2,1,2,v,1,0⟩
    else if a=1 then ⟨3,2,w,0,v,1,0⟩
    else ⟨q,1,w,1,v,1,2⟩
  else if w=2 then
    if v=2 then ⟨q,1,w,1,v,1,2⟩ else ⟨2,1,w,2,0,0,0⟩
  else if a=3 then ⟨q,1,w,1,v,1,2⟩
  else ⟨3,2,0,0,v,1,if v=2 then a else 0⟩

def spec : Spec where
  q:=q
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    have hS:s=0∨s=1∨s=2∨s=3:=by change s<4 at hs;omega
    have hA:a=0∨a=1∨a=2∨a=3:=by omega
    have hW:w=0∨w=1∨w=2:=by omega
    have hV:v=0∨v=1∨v=2:=by omega
    rcases hS with rfl|rfl|rfl|rfl <;> rcases hA with rfl|rfl|rfl|rfl <;>
      rcases hW with rfl|rfl|rfl <;> rcases hV with rfl|rfl|rfl <;> decide

def run (F : Word) (c : Config) (n : Nat) : Config := iter (step .search (some (code spec)) F) c n

theorem run_add (F : Word) (c : Config) (m n : Nat) :
    run F c (m+n)=run F (run F c m) n := by unfold run;exact iter_add _ _ _ _

def P (T x m : Nat) : Config := cfg T 1 x 1 (m+1) (tape T 0) (tape T m) []
def H (T x n m : Nat) (out : Word) : Config := cfg T 2 x (n+1) m (tape T n) (tape T m) out
def D (T x n m : Nat) (out : Word) : Config := cfg T 3 x n m (tape T n) (tape T m) out

theorem start (F : Word) (T : Nat) :
    run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) 1=P T 1 0 := by
  simp only [run,iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (by simp [zeroTape]) (by simp [zeroTape])]
  simp [spec,action,P,inputSymbol,moveInput,moveHead,appendAction,zeroTape,tape_init]

theorem prefix_true (pre w : Word) (T m : Nat) (hm:m<T) :
    run (pre++true::w) (P T (pre.length+1) m) 1=P T (pre.length+2) (m+1) := by
  unfold P run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),
    PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++true::w).length+1:=by simp
  simp [spec,action,bitNat,moveInput,moveHead,tape_push _ _ hm,Nat.min_eq_right hh,Nat.add_assoc,appendAction]

theorem prefix_false (pre w : Word) (T m : Nat) (hm:m<T) :
    run (pre++false::w) (P T (pre.length+1) m) 1=H T (pre.length+2) 0 m [] := by
  unfold P H run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),
    PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++false::w).length+1:=by simp
  simp [spec,action,bitNat,moveInput,moveHead,Nat.min_eq_right hh,appendAction]

theorem prefix_eof (pre : Word) (T m : Nat) (hm:m<T) :
    run pre (P T (pre.length+1) m) 1=cfg T q (pre.length+1) 1 (m+1) (tape T 0) (tape T m) (mark []) := by
  unfold P run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),PaperI.NativeSATTape.input_at_end]
  simp [spec,action,moveInput,moveHead,appendAction,mark]

theorem head_true (pre w : Word) (T n m : Nat) (hn:n<T) (hm:m<T) (out : Word) :
    run (pre++true::w) (H T (pre.length+1) n m out) 1=H T (pre.length+2) (n+1) m out := by
  unfold H run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++true::w).length+1:=by simp
  simp [spec,action,bitNat,moveInput,moveHead,tape_push _ _ hn,Nat.min_eq_right hh,Nat.add_assoc,appendAction]

theorem head_false (pre w : Word) (T n m : Nat) (hn:n<T) (hm:m<T) (out : Word) :
    run (pre++false::w) (H T (pre.length+1) n m out) 1=D T (pre.length+2) n m out := by
  unfold H D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++false::w).length+1:=by simp
  simp [spec,action,bitNat,moveInput,moveHead,Nat.min_eq_right hh,appendAction]

theorem head_eof (pre : Word) (T n m : Nat) (hn:n<T) (hm:m<T) (out : Word) :
    run pre (H T (pre.length+1) n m out) 1=cfg T q (pre.length+1) (n+1) m (tape T n) (tape T m) (mark out) := by
  unfold H run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),PaperI.NativeSATTape.input_at_end]
  simp [spec,action,moveInput,moveHead,appendAction,mark]

def delta (m : Nat) (b : Bool) : Word := if m=0 then [b] else []

theorem data_bit (pre w : Word) (b : Bool) (T n m : Nat) (hn:n<T) (hp:0<n) (hm:m<T) (out : Word) :
    run (pre++b::w) (D T (pre.length+1) n m out) 1=D T (pre.length+2) (n-1) m (out++delta m b) := by
  unfold D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),PaperI.NativeSATToken.inputSymbol_data,
    data_read T n (by omega),if_neg (by omega : n≠0),data_read T m (by omega)]
  have hh:pre.length+2≤(pre++b::w).length+1:=by simp
  by_cases hz:m=0
  · have hset: (tape T m).set m 2=tape T m:=by
      have e:=set_same (tape T m) m
      rw [data_read T m (by omega),if_pos hz] at e;exact e
    subst m
    cases b <;> simp [spec,action,bitNat,moveInput,moveHead,tape_pop T n hp (by omega),hset,Nat.min_eq_right hh,appendAction,delta]
  · have hset: (tape T m).set m 1=tape T m:=by
      have e:=set_same (tape T m) m
      rw [data_read T m (by omega),if_neg hz] at e;exact e
    cases b <;> simp [spec,action,bitNat,moveInput,moveHead,tape_pop T n hp (by omega),hz,hset,Nat.min_eq_right hh,appendAction,delta]

theorem data_eof (pre : Word) (T n m : Nat) (hn:n<T) (hp:0<n) (hm:m<T) (out : Word) :
    run pre (D T (pre.length+1) n m out) 1=cfg T q (pre.length+1) n m (tape T n) (tape T m) (mark out) := by
  unfold D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),PaperI.NativeSATTape.input_at_end,
    data_read T n (by omega),if_neg (by omega : n≠0)]
  have hset:(tape T n).set n 1=tape T n:=by
    have he:=set_same (tape T n) n
    rw [data_read T n (by omega),if_neg (by omega : n≠0)] at he;exact he
  simp [spec,action,moveInput,moveHead,hset,appendAction,mark]

theorem data_finish (pre w : Word) (T : Nat) (hT:0<T) (out : Word) :
    run (pre++w) (D T (pre.length+1) 0 0 out) 1=cfg T q (pre.length+1) 0 0 (tape T 0) (tape T 0) (mark out) := by
  unfold D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),data_read T 0 (by omega)]
  have hh:pre.length+1≤(pre++w).length+1:=by simp
  have hset:(tape T 0).set 0 2=tape T 0:=by
    have e:=set_same (tape T 0) 0
    rw [data_read T 0 (by omega)] at e;exact e
  simp [spec,action,moveInput,moveHead,hset,appendAction,mark,Nat.min_eq_right hh]

theorem data_skip (pre w : Word) (T m : Nat) (hp:0<m) (hm:m<T) (out : Word) :
    run (pre++w) (D T (pre.length+1) 0 m out) 1=H T (pre.length+1) 0 (m-1) out := by
  unfold H D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),
    data_read T 0 (by omega),data_read T m (by omega),if_neg (by omega : m≠0)]
  have hh:pre.length+1≤(pre++w).length+1:=by simp
  have hset:(tape T 0).set 0 2=tape T 0:=by
    have e:=set_same (tape T 0) 0
    rw [data_read T 0 (by omega)] at e;exact e
  simp [spec,action,moveInput,moveHead,hset,tape_pop T m hp (by omega),appendAction,Nat.min_eq_right hh]

#print axioms prefix_true
#print axioms head_false
#print axioms data_bit
#print axioms data_skip
#print axioms data_finish
end ATG.PaperII.PCMIndexNative
