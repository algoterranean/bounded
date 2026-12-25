import PaperIIPCMRemaining1054
/-! Actual ordinary fixed-word emitter and unary-length encoder, required
for literal PCM certificate assembly. Both are genuine native programs
with actual append actions and fixed positive polynomial clocks. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.ProducerBasic
open PaperI.Native PCMSearchTwin PCMKernelClosure
open PCMClockSplice (zeroTape zero_good read_good)
open PCMNormalizeSearch (TotalRaw baseRun)
open PCMSearchPhase (run)
open PCMCutoff (iter)
open PCMSearchBuffer (digit)

def constSpec (w:Word):Spec where
  q:=w.length+1
  action s _ a b:=⟨s+1,1,a,1,b,1,if s<w.length then digit (w.getD s false) else 2⟩
  pos:=by omega
  legal:=by
    intro s a x y hs ha hx hy
    simp [hx,hy]
    refine ⟨by omega,?_⟩
    split
    · simp [digit]
      split <;> decide
    · decide

theorem const_run (w X:Word) (T n:Nat) (hn:n≤w.length) :
    run (constSpec w) X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n=
      cfg T n 0 0 0 (zeroTape T) (zeroTape T) (w.take n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change step .search (some (code (constSpec w))) X
      (run (constSpec w) X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n)=_
    rw [ih (by omega),step_live _ _ _ _ _ _ _ _ _ _ (by change n<w.length+1;omega)
      (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
    have hh:n<w.length:=by omega
    have hbit:w.getD n false=w[n]:=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    simp only [constSpec,hh,if_true,moveInput,moveHead,Nat.add_sub_cancel,zeroTape,
      Nat.zero_add,Nat.min_zero,PCMRight.set_same]
    rw [hbit,List.take_succ_eq_append_getElem hh]
    cases he:w[n] <;> simp [digit,appendAction,he]

theorem const_complete (w X:Word) (T:Nat) :
    run (constSpec w) X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (w.length+1)=
      cfg T (constSpec w).q 0 0 0 (zeroTape T) (zeroTape T) (mark w) := by
  change step .search (some (code (constSpec w))) X
    (run (constSpec w) X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) w.length)=_
  rw [const_run _ _ _ _ (by omega),List.take_length,step_live _ _ _ _ _ _ _ _ _ _
    (by change w.length<w.length+1;omega) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
  simp [constSpec,moveInput,moveHead,appendAction,mark]

theorem le_pow (n:Nat):n≤2^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have hp:0<2^n:=Nat.pow_pos (by decide)
    rw [Nat.pow_succ];omega

theorem const_total (w:Word) : TotalRaw (fun _=>mark w) := by
  refine ⟨constSpec w,w.length+1,by omega,?_⟩
  intro X T hT
  have hb:2≤X.length+2:=by omega
  have hpow: w.length+1≤(X.length+2)^(w.length+1):=(le_pow _).trans (Nat.pow_le_pow_left hb _)
  refine ⟨w.length+1,hpow,?_,?_⟩
  · change (run (constSpec w) X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (w.length+1)).state=_
    rw [const_complete];rfl
  · change (run (constSpec w) X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (w.length+1)).output=_
    rw [const_complete];rfl

theorem const_rep (w:Word):WRep (fun _=>w) :=
  PCMTotalSerial.to_WRep _ (const_total w)

def unarySpec:Spec where
  q:=1
  action _ a w v:=
    if a=3 then ⟨1,1,w,1,v,1,2⟩ else ⟨0,2,w,1,v,1,if a=0 then 0 else 2⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;split <;> (try split) <;> simp [hw,hv]

theorem unary_start (X:Word) (T:Nat):
    step .search (some (code unarySpec)) X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) [])=
      cfg T 0 1 0 0 (zeroTape T) (zeroTape T) [] := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
  simp [unarySpec,inputSymbol,moveInput,moveHead,appendAction]

theorem unary_step (X:Word) (T i:Nat) (hi:i<X.length):
    step .search (some (code unarySpec)) X
      (cfg T 0 (i+1) 0 0 (zeroTape T) (zeroTape T) (List.replicate i true))=
    cfg T 0 (i+2) 0 0 (zeroTape T) (zeroTape T) (List.replicate (i+1) true) := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
  have ha:inputSymbol X (i+1)≠0∧inputSymbol X (i+1)≠3:=by
    simp [inputSymbol,show i+1≤X.length by omega,bitNat]
    split <;> decide
  simp [unarySpec,ha.1,ha.2,moveInput,moveHead,appendAction,Nat.min_eq_right (show i+2≤X.length+1 by omega),
    PCMTablesTail.rep_tail i]

theorem unary_run (X:Word) (T i:Nat) (hi:i≤X.length):
    run unarySpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (i+1)=
      cfg T 0 (i+1) 0 0 (zeroTape T) (zeroTape T) (List.replicate i true) := by
  induction i with
  | zero=>exact unary_start _ _
  | succ i ih=>
    change step .search (some (code unarySpec)) X
      (run unarySpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (i+1))=_
    rw [ih (by omega)]
    exact unary_step _ _ _ (by omega)

theorem unary_total : TotalRaw (fun X=>mark (List.replicate X.length true)) := by
  refine ⟨unarySpec,1,by decide,?_⟩
  intro X T hT
  have he:run unarySpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (X.length+2)=
      cfg T unarySpec.q (X.length+1) 0 0 (zeroTape T) (zeroTape T) (mark (List.replicate X.length true)):=by
    change step .search (some (code unarySpec)) X
      (run unarySpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (X.length+1))=_
    rw [unary_run _ _ _ (by omega),step_live _ _ _ _ _ _ _ _ _ _
      (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
    simp [unarySpec,inputSymbol,moveInput,moveHead,appendAction,mark]
  refine ⟨X.length+2,by simp,?_,?_⟩
  · change (run unarySpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (X.length+2)).state=_
    rw [he];rfl
  · change (run unarySpec X (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (X.length+2)).output=_
    rw [he];rfl
theorem unary_rep : WRep (fun X=>List.replicate X.length true):=PCMTotalSerial.to_WRep _ unary_total
#print axioms const_run
#print axioms const_complete
#print axioms le_pow
#print axioms const_total
#print axioms const_rep
#print axioms unary_start
#print axioms unary_step
#print axioms unary_run
#print axioms unary_total
#print axioms unary_rep
end ATG.PaperII.ProducerBasic
