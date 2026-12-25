import PaperIIPCMRecordLocal
import PaperIIPCMVerifyLexNative
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMListNative
open PaperI.Native PCMKernelClosure PCMDecisionTwin
open PCMRight (tape tape_read tape_init tape_push tape_pop set_same)
open PCMCutoff (iter iter_add)

def q : Nat := 5
def action (s a w v : Nat) : Action :=
  if s=0 then ⟨1,2,2,2,2,2⟩
  else if s=1 then
    if a=2 then ⟨1,2,1,2,v,1⟩
    else if a=1 then ⟨2,2,w,0,v,1⟩
    else ⟨3,1,w,0,v,0⟩
  else if s=2 then
    if w=2 then ⟨1,1,w,2,1,2⟩
    else if a=3 then ⟨q+1,1,w,1,v,1⟩
    else ⟨2,2,0,0,v,1⟩
  else if s=3 then
    if w=1 then ⟨4,1,w,0,v,1⟩ else ⟨q+1,1,w,1,v,1⟩
  else if w=2 && v=2 then ⟨q,1,w,1,v,1⟩
  else if w=1 && v=1 then ⟨4,1,w,0,v,0⟩
  else ⟨q+1,1,w,1,v,1⟩

def spec : Spec where
  q:=q
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    have hS:s=0∨s=1∨s=2∨s=3∨s=4:=by change s<5 at hs;omega
    have hA:a=0∨a=1∨a=2∨a=3:=by omega
    have hW:w=0∨w=1∨w=2:=by omega
    have hV:v=0∨v=1∨v=2:=by omega
    rcases hS with rfl|rfl|rfl|rfl|rfl <;> rcases hA with rfl|rfl|rfl|rfl <;>
      rcases hW with rfl|rfl|rfl <;> rcases hV with rfl|rfl|rfl <;> decide

def run (F : Word) (c : Config) (n : Nat) : Config :=
  iter (step .decision (some (code spec)) F) c n

theorem run_add (F : Word) (c : Config) (m n : Nat) :
    run F c (m+n)=run F (run F c m) n := by unfold run;exact iter_add _ _ _ _

def H (T x n m : Nat) : Config := cfg T 1 x (n+1) (m+1) (tape T n) (tape T m)
def D (T x n m : Nat) : Config := cfg T 2 x n (m+1) (tape T n) (tape T m)
def C (T x N M n m : Nat) : Config := cfg T 4 x n m (tape T N) (tape T M)

theorem top_read (T n : Nat) (h:n<T) : (tape T n).getD (n+1) 0=0:=by
  rw [tape_read _ _ _ (by omega)];simp

theorem data_read (T n : Nat) (h:n≤T) : (tape T n).getD n 0=(if n=0 then 2 else 1):=by
  rw [tape_read _ _ _ h];simp

theorem good_read (T n j : Nat) (h:j≤T) : (tape T n).getD j 0<3:=by
  rw [tape_read _ _ _ h];split <;> (try split) <;> decide

theorem start (F : Word) (T : Nat) :
    run F (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0)) 1=H T 1 0 0 := by
  simp only [run,iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (by simp) (by simp)]
  simp [spec,action,H,inputSymbol,moveInput,moveHead,tape_init]

theorem head_true (pre w : Word) (T n m : Nat) (hn:n<T) (hm:m<T) :
    run (pre++true::w) (H T (pre.length+1) n m) 1=H T (pre.length+2) (n+1) m := by
  unfold H run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (by rw [top_read _ _ hn];decide) (by rw [top_read _ _ hm];decide),
    PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++true::w).length+1:=by simp
  have hset:(tape T m).set (m+1) 0=tape T m:=by rw [←top_read _ _ hm,set_same]
  simp [spec,action,bitNat,moveInput,moveHead,top_read _ _ hn,top_read _ _ hm,tape_push _ _ hn,hset,Nat.min_eq_right hh,Nat.add_assoc]

theorem head_false (pre w : Word) (T n m : Nat) (hn:n<T) (hm:m<T) :
    run (pre++false::w) (H T (pre.length+1) n m) 1=D T (pre.length+2) n m := by
  unfold H D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (by rw [top_read _ _ hn];decide) (by rw [top_read _ _ hm];decide),
    PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++false::w).length+1:=by simp
  simp [spec,action,bitNat,moveInput,moveHead,set_same,Nat.min_eq_right hh]

theorem data_bit (pre w : Word) (b : Bool) (T n m : Nat) (hn:n<T) (hp:0<n) (hm:m<T) :
    run (pre++b::w) (D T (pre.length+1) n m) 1=D T (pre.length+2) (n-1) m := by
  unfold D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (by rw [top_read _ _ hm];decide),
    PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++b::w).length+1:=by simp
  rw [data_read T n (by omega),if_neg (by omega : n≠0)]
  cases b <;> simp [spec,action,bitNat,moveInput,moveHead,tape_pop T n hp (by omega),set_same,Nat.min_eq_right hh]

theorem data_zero (pre w : Word) (T m : Nat) (hm:m<T) :
    run (pre++w) (D T (pre.length+1) 0 m) 1=H T (pre.length+1) 0 (m+1) := by
  unfold H D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (by rw [top_read _ _ hm];decide)]
  have hh:pre.length+1≤(pre++w).length+1:=by simp
  rw [data_read T 0 (by omega)]
  have hset:(tape T 0).set 0 2=tape T 0:=by rw [←show (tape T 0).getD 0 0=2 by rw [data_read T 0 (by omega)];rfl,set_same]
  simp [spec,action,moveInput,moveHead,hset,tape_push _ _ hm,Nat.min_eq_right hh]

theorem data_eof (pre : Word) (T n m : Nat) (hn:n<T) (hp:0<n) (hm:m<T) :
    run pre (D T (pre.length+1) n m) 1=cfg T (q+1) (pre.length+1) n (m+1) (tape T n) (tape T m) := by
  unfold D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (by rw [top_read _ _ hm];decide),
    PaperI.NativeSATTape.input_at_end]
  rw [data_read T n (by omega),if_neg (by omega : n≠0)]
  have hset:(tape T n).set n 1=tape T n:=by rw [←show (tape T n).getD n 0=1 by rw [data_read T n (by omega),if_neg (by omega : n≠0)],set_same]
  simp [spec,action,moveInput,moveHead,set_same,hset]

theorem head_eof (pre : Word) (T n m : Nat) (hn:n<T) (hm:m<T) :
    run pre (H T (pre.length+1) n m) 1=cfg T 3 (pre.length+1) n m (tape T n) (tape T m) := by
  unfold H run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),
    PaperI.NativeSATTape.input_at_end]
  simp [spec,action,moveInput,moveHead,set_same]

theorem eof_zero (pre : Word) (T m : Nat) (hm:m<T) :
    run pre (cfg T 3 (pre.length+1) 0 m (tape T 0) (tape T m)) 1=
      cfg T (q+1) (pre.length+1) 0 m (tape T 0) (tape T m) := by
  simp only [run,iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega))]
  rw [data_read T 0 (by omega)]
  have hset:(tape T 0).set 0 2=tape T 0:=by rw [←show (tape T 0).getD 0 0=2 by rw [data_read T 0 (by omega)];rfl,set_same]
  simp [spec,action,moveInput,moveHead,set_same,hset]

theorem eof_pos (pre : Word) (T n m : Nat) (hn:n<T) (hp:0<n) (hm:m<T) :
    run pre (cfg T 3 (pre.length+1) n m (tape T n) (tape T m)) 1=
      C T (pre.length+1) n m (n-1) m := by
  unfold C run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega))]
  rw [data_read T n (by omega),if_neg (by omega : n≠0)]
  have hset:(tape T n).set n 1=tape T n:=by rw [←show (tape T n).getD n 0=1 by rw [data_read T n (by omega),if_neg (by omega : n≠0)],set_same]
  simp [spec,action,moveInput,moveHead,set_same,hset]
end ATG.PaperII.PCMListNative
