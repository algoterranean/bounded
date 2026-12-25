import PaperIIPCMVerifyLexSemantics
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyLexNative
open PaperI.Native PCMKernelClosure
open PCMDecisionCounter
open PCMVerifyLexSemantics (next scanMode threeInduction)
open PCMCutoff (iter iter_add)
open PCMRight (set_same)

def q:Nat:=29
def base (m : Nat):Nat:=1+7*m
def first (m : Nat) (b : Bool):Nat:=base m+1+bitNat b
def second (m : Nat) (b c : Bool):Nat:=base m+3+2*bitNat b+bitNat c

def bitNext (s : Nat) (b : Bool):Nat:=
  let m:=(s-1)/7
  let i:=(s-1)%7
  if i=0 then first m b
  else if i<3 then base m+3+2*(i-1)+bitNat b
  else match next m (2*(i-3)+bitNat b) with
    | none=>q+1
    | some m'=>base m'

theorem bitNext_legal (s : Nat) (b : Bool) (hs:s<q) :
    bitNext s b≤q+1 ∧ bitNext s b≠q := by
  have he:∀ (s : Fin 29) (b : Bool),bitNext s.val b≤q+1 ∧ bitNext s.val b≠q:=by decide
  exact he ⟨s,hs⟩ b

theorem bit_base (m : Nat) (b : Bool) : bitNext (base m) b=first m b := by
  have h:(base m-1)/7=m:=by unfold base;omega
  have h':(base m-1)%7=0:=by unfold base;omega
  simp [bitNext,h,h']

theorem bit_first (m : Nat) (b c : Bool) : bitNext (first m b) c=second m b c := by
  have hb:bitNat b<2:=by cases b <;> decide
  have h:(first m b-1)/7=m:=by unfold first base;omega
  have h':(first m b-1)%7=1+bitNat b:=by unfold first base;omega
  simp [bitNext,h,h',second,show 1+bitNat b<3 by omega]

theorem bit_second (m : Nat) (b c d : Bool) :
    bitNext (second m b c) d=((next m (4*bitNat b+2*bitNat c+bitNat d)).map base).getD (q+1) := by
  have hb:bitNat b<2:=by cases b <;> decide
  have hc:bitNat c<2:=by cases c <;> decide
  have h:(second m b c-1)/7=m:=by unfold second base;omega
  have h':(second m b c-1)%7=3+2*bitNat b+bitNat c:=by unfold second base;omega
  simp [bitNext,h,h',show ¬3+2*bitNat b+bitNat c<3 by omega]
  rw [show 2*(3+2*bitNat b+bitNat c-3)+bitNat d=4*bitNat b+2*bitNat c+bitNat d by omega]
  cases next m (4*bitNat b+2*bitNat c+bitNat d) <;> rfl

def scanBits : Word→Nat→Bool
  | [],s=>s==base 0
  | b::w,s=>if s<q then scanBits w (bitNext s b) else false

theorem scanBits_reject (w : Word) : scanBits w (q+1)=false := by cases w <;> simp [scanBits,q,base]

theorem next_mode_bound (m tok m' : Nat) (h:next m tok=some m') : m'<4 := by
  unfold next at h
  split at h <;> try injection h <;> try omega
  split at h <;> try injection h <;> try omega
  split at h <;> try injection h <;> try omega
  split at h <;> try injection h <;> try omega
  split at h
  · injection h;omega
  · contradiction

theorem scanBits_exact (w : Word) (m : Nat) (hm:m<4) : scanBits w (base m)=scanMode w m := by
  induction w using threeInduction generalizing m with
  | nil=>simp [scanBits,scanMode,base]
  | singleton b=>
    have h:base m<q:=by unfold base q;omega
    simp only [scanBits,scanMode,if_pos h,bit_base]
    have hn:first m b≠base 0:=by unfold first base;omega
    simp [hn]
  | pair b c=>
    have h:base m<q:=by unfold base q;omega
    have hb:bitNat b<2:=by cases b <;> decide
    have h1:first m b<q:=by unfold first base q;omega
    simp only [scanBits,scanMode,if_pos h,bit_base,if_pos h1,bit_first]
    have hn:second m b c≠base 0:=by unfold second base;omega
    simp [hn]
  | step b c d w ih=>
    have hb:bitNat b<2:=by cases b <;> decide
    have hc:bitNat c<2:=by cases c <;> decide
    have h:base m<q:=by unfold base q;omega
    have h1:first m b<q:=by unfold first base q;omega
    have h2:second m b c<q:=by unfold second base q;omega
    simp only [scanBits,scanMode,if_pos h,bit_base,if_pos h1,bit_first,if_pos h2,bit_second]
    cases he:next m (4*bitNat b+2*bitNat c+bitNat d) with
    | none=>simp [he,scanBits_reject]
    | some m'=>simpa [he] using ih m' (next_mode_bound _ _ _ he)

def action (s a w : Nat) : Action :=
  if s=0 then ⟨base 0,2,w,1⟩
  else if a=1∨a=2 then ⟨bitNext s (a==2),2,w,1⟩
  else if a=3 ∧ s=base 0 then ⟨q,1,w,1⟩ else ⟨q+1,1,w,1⟩

def spec : Spec where
  q:=q
  action:=action
  pos:=by decide
  legal:=by
    intro s a w hs ha hw
    unfold action
    split
    · simp [base,q,hw]
    · split
      · exact ⟨(bitNext_legal s _ hs).1,by simp,hw,by simp⟩
      · split <;> simp [q,hw]

def zero (T : Nat) := List.replicate (T+1) 0

def run (F : Word) (c : Config) (n : Nat) : Config :=
  iter (step .decision (some (code spec)) F) c n

theorem dataStep (pre w : Word) (b : Bool) (T s : Nat) (hs:s<q) (h0:s≠0) :
    step .decision (some (code spec)) (pre++b::w) (cfg T s (pre.length+1) 0 (zero T))=
      cfg T (bitNext s b) (pre.length+2) 0 (zero T) := by
  rw [step_live _ _ _ _ _ _ _ hs (by simp [zero]),PaperI.NativeSATToken.inputSymbol_data]
  have hle:pre.length+2≤(pre++b::w).length+1:=by simp
  cases b <;> simp [spec,action,h0,bitNat,zero,moveInput,moveHead,Nat.min_eq_right hle]

theorem eofStep (pre : Word) (T s : Nat) (hs:s<q) (h0:s≠0) :
    step .decision (some (code spec)) pre (cfg T s (pre.length+1) 0 (zero T))=
      cfg T (if s=base 0 then q else q+1) (pre.length+1) 0 (zero T) := by
  rw [step_live _ _ _ _ _ _ _ hs (by simp [zero]),PaperI.NativeSATTape.input_at_end]
  simp [spec,action,h0,zero,moveInput,moveHead]
  split <;> simp_all

theorem bitNext_nonzero (s : Nat) (b : Bool) : bitNext s b≠0 := by
  unfold bitNext first base
  dsimp only
  split <;> try omega
  split <;> try omega
  cases next ((s-1)/7) (2*((s-1)%7-3)+bitNat b) <;> simp [q,base]

/-- Actual native DFA processing the marker-stripped lexical body:
one real transition per consumed bit, plus at most one real EOF row. -/
theorem scanRun (pre w : Word) (T s : Nat) (hs:s<q) (h0:s≠0) :
    ∃ t≤w.length+1,∃ h,run (pre++w) (cfg T s (pre.length+1) 0 (zero T)) t=
      cfg T (if scanBits w s then q else q+1) h 0 (zero T) := by
  induction w generalizing pre s with
  | nil=>
    refine ⟨1,by simp,pre.length+1,?_⟩
    simpa [run,iter,scanBits] using eofStep pre T s hs h0
  | cons b w ih=>
    let u:=bitNext s b
    have hu:=bitNext_legal s b hs
    have hstep:run (pre++b::w) (cfg T s (pre.length+1) 0 (zero T)) 1=
        cfg T u (pre.length+2) 0 (zero T):=by simpa [run,iter,u] using dataStep pre w b T s hs h0
    by_cases ht:u<q
    · obtain ⟨t,htb,h,hr⟩:=ih (pre++[b]) u ht (bitNext_nonzero _ _)
      refine ⟨1+t,by simp;omega,h,?_⟩
      have hF:(pre++[b])++w=pre++b::w:=by simp
      rw [hF,show (pre++[b]).length+1=pre.length+2 by simp] at hr
      unfold run
      rw [iter_add]
      change run (pre++b::w) (run (pre++b::w) (cfg T s (pre.length+1) 0 (zero T)) 1) t=_
      rw [hstep,hr]
      simp [scanBits,hs,u]
    · have he:u=q+1:=by have h1:=hu.1;have h2:=hu.2;change u≤q+1 at h1;change u≠q at h2;omega
      refine ⟨1,by simp,pre.length+2,?_⟩
      rw [hstep,he]
      change _=cfg T (if scanBits (b::w) s then q else q+1) _ _ _
      have hU:bitNext s b=q+1:=he
      simp [scanBits,hs,hU,scanBits_reject]

theorem grammar_rep : BRep (fun w=>scanMode w 0) := by
  refine ⟨routine spec 1,fun w=>?_⟩
  let T:=(w.length+2)^2
  have hs:run w (cfg T 0 0 0 (zero T)) 1=cfg T (base 0) 1 0 (zero T):=by
    unfold run
    simp only [iter]
    rw [step_live _ _ _ _ _ _ _ (by decide) (by simp [zero])]
    simp [spec,action,base,moveInput,moveHead,zero]
  obtain ⟨t,ht,h,hr⟩:=scanRun [] w T (base 0) (by decide) (by decide)
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hr
  rw [scanBits_exact w 0 (by decide)] at hr
  have hrun:iter (step .decision (some (code spec)) w) (cfg T 0 0 0 (zero T)) (1+t)=
    cfg T (if scanMode w 0 then spec.q else spec.q+1) h 0 (zero T):=by
    rw [iter_add]
    change run w (run w (cfg T 0 0 0 (zero T)) 1) t=_
    rw [hs]
    exact hr
  have hT:w.length+2≤T:=by unfold T;rw [pow_two];nlinarith
  have htT:1+t≤(w.length+2)^2:=by change w.length+2≤(w.length+2)^2 at hT;omega
  exact routine_correct spec 1 w (1+t) h 0 (zero T) (scanMode w 0) htT hrun

#print axioms scanBits_exact
#print axioms scanRun
#print axioms grammar_rep
end ATG.PaperII.PCMVerifyLexNative
