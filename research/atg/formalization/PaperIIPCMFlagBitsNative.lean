import PaperIIPCMIndexScan
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMFlagBitsNative
open PaperI.Native PCMKernelClosure PCMSearchTwin
open PCMRight (tape tape_read tape_init tape_push tape_pop set_same)
open PCMListNative (data_read good_read)
open PCMClockSplice (zeroTape zero_good read_good)
open PCMCutoff (iter iter_add)

/-- Actual one active work tape with literal frame countdown. Header
control tracks zero, one, or many strokes, so only a genuine single
true payload emits its literal Boolean bit. No per-field trusted result. -/
def q : Nat:=6
def action (s a w v : Nat) : Action :=
  if s=0 then ⟨1,2,2,2,v,1,0⟩
  else if s≤3 then
    if a=2 then ⟨min 3 (s+1),2,1,2,v,1,0⟩
    else if a=1 then ⟨if s=2 then 5 else 4,2,w,0,v,1,0⟩
    else ⟨q,1,w,1,v,1,2⟩
  else if w=2 then ⟨1,1,w,2,v,1,0⟩
  else if a=3 then ⟨q,1,w,1,v,1,2⟩
  else ⟨4,2,0,0,v,1,if s=5 then a else 0⟩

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
    rcases hS with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hA with rfl|rfl|rfl|rfl <;>
      rcases hW with rfl|rfl|rfl <;> rcases hV with rfl|rfl|rfl <;> decide

def run (F : Word) (c : Config) (n : Nat) : Config := iter (step .search (some (code spec)) F) c n

theorem run_add (F : Word) (c : Config) (m n : Nat) :
    run F c (m+n)=run F (run F c m) n := by unfold run;exact iter_add _ _ _ _

def tag (n : Nat):Nat := min 3 (n+1)
def H (T x n : Nat) (out : Word):Config := cfg T (tag n) x (n+1) 0 (tape T n) (zeroTape T) out
def D (T x n : Nat) (one : Bool) (out : Word):Config := cfg T (if one then 5 else 4) x n 0 (tape T n) (zeroTape T) out

theorem tag_legal (n : Nat) : 0<tag n ∧ tag n≤3:=by unfold tag;omega
theorem tag_next (n : Nat) : min 3 (tag n+1)=tag (n+1):=by unfold tag;omega
theorem tag_one (n : Nat):tag n=2↔n=1:=by unfold tag;omega

theorem start (F : Word) (T : Nat) :
    run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) 1=H T 1 0 [] :=by
  simp only [run,iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
  simp [spec,action,H,tag,inputSymbol,moveInput,moveHead,appendAction,zeroTape,tape_init]

theorem head_true (pre w : Word) (T n : Nat) (hn:n<T) (out : Word) :
    run (pre++true::w) (H T (pre.length+1) n out) 1=H T (pre.length+2) (n+1) out :=by
  unfold H run
  simp only [iter]
  have hs:=tag_legal n
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change tag n<6;omega) (good_read _ _ _ (by omega)) (read_good _ _ (zero_good _)),PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++true::w).length+1:=by simp
  simp [spec,action,show tag n≠0 by omega,hs.2,tag_next,bitNat,moveInput,moveHead,tape_push _ _ hn,Nat.min_eq_right hh,Nat.add_assoc,appendAction]

theorem head_false (pre w : Word) (T n : Nat) (hn:n<T) (out : Word) :
    run (pre++false::w) (H T (pre.length+1) n out) 1=D T (pre.length+2) n (n==1) out :=by
  unfold H D run
  simp only [iter]
  have hs:=tag_legal n
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change tag n<6;omega) (good_read _ _ _ (by omega)) (read_good _ _ (zero_good _)),PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++false::w).length+1:=by simp
  simp [spec,action,show tag n≠0 by omega,hs.2,tag_one,bitNat,moveInput,moveHead,Nat.min_eq_right hh,appendAction]

theorem head_eof (pre : Word) (T n : Nat) (hn:n<T) (out : Word) :
    run pre (H T (pre.length+1) n out) 1=cfg T q (pre.length+1) (n+1) 0 (tape T n) (zeroTape T) (mark out) :=by
  unfold H run
  simp only [iter]
  have hs:=tag_legal n
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change tag n<6;omega) (good_read _ _ _ (by omega)) (read_good _ _ (zero_good _)),PaperI.NativeSATTape.input_at_end]
  simp [spec,action,show tag n≠0 by omega,hs.2,moveInput,moveHead,appendAction,mark]

def emit (one b : Bool):Word:=if one then [b] else []

theorem data_bit (pre w : Word) (b one : Bool) (T n : Nat) (hn:n<T) (hp:0<n) (out : Word) :
    run (pre++b::w) (D T (pre.length+1) n one out) 1=D T (pre.length+2) (n-1) false (out++emit one b) :=by
  unfold D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by cases one <;> decide) (good_read _ _ _ (by omega)) (read_good _ _ (zero_good _)),PaperI.NativeSATToken.inputSymbol_data,
    data_read T n (by omega),if_neg (by omega : n≠0)]
  have hh:pre.length+2≤(pre++b::w).length+1:=by simp
  cases one <;> cases b <;> simp [spec,action,bitNat,moveInput,moveHead,tape_pop T n hp (by omega),Nat.min_eq_right hh,appendAction,emit]

theorem data_zero (pre w : Word) (T : Nat) (hT:0<T) (out : Word) :
    run (pre++w) (D T (pre.length+1) 0 false out) 1=H T (pre.length+1) 0 out :=by
  unfold H D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (read_good _ _ (zero_good _)),data_read T 0 (by omega)]
  have hh:pre.length+1≤(pre++w).length+1:=by simp
  have he:(tape T 0).set 0 2=tape T 0:=by
    have e:=set_same (tape T 0) 0
    rw [data_read T 0 (by omega)] at e;exact e
  simp [spec,action,tag,moveInput,moveHead,he,Nat.min_eq_right hh,appendAction]

theorem data_eof (pre : Word) (one : Bool) (T n : Nat) (hn:n<T) (hp:0<n) (out : Word) :
    run pre (D T (pre.length+1) n one out) 1=cfg T q (pre.length+1) n 0 (tape T n) (zeroTape T) (mark out) :=by
  unfold D run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by cases one <;> decide) (good_read _ _ _ (by omega)) (read_good _ _ (zero_good _)),PaperI.NativeSATTape.input_at_end,
    data_read T n (by omega),if_neg (by omega : n≠0)]
  have he:(tape T n).set n 1=tape T n:=by
    have e:=set_same (tape T n) n
    rw [data_read T n (by omega),if_neg (by omega : n≠0)] at e;exact e
  cases one <;> simp [spec,action,moveInput,moveHead,he,appendAction,mark]

#print axioms data_bit
#print axioms head_false
end ATG.PaperII.PCMFlagBitsNative
