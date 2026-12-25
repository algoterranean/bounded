import PaperIIPCMListCountSemantics
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMListCountNative
open PaperI.Native PCMKernelClosure
open PCMListNative (good_read)
open PCMListScan (scan cfgMode scan_run)
open PCMListCountRun (count accept_count count_bound)
open PCMClockSplice (zeroTape zero_good read_good)
open PCMCutoff (iter iter_add)
open PCMSearchTwin
open PCMRight (tape tape_read set_same)

def action (s a w v : Nat) : Action :=
  if s<5 then
    let r:=PCMListNative.action s a w v
    ⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,0⟩
  else if s=5 then ⟨7,1,w,1,v,2,0⟩
  else if s=6 then ⟨8,1,w,1,v,1,2⟩
  else if v=1 then ⟨7,1,w,1,v,2,2⟩
  else ⟨8,1,w,1,v,1,2⟩

def spec : Spec where
  q:=8
  action:=action
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=PCMListNative.spec.legal s a w v h ha hw hv
      change (PCMListNative.action s a w v).dest≤5+1 at hd
      dsimp only
      exact ⟨by omega,hi,h1,h2,h3,h4,by decide⟩
    · split <;> try simp [hw,hv]
      split <;> try simp [hw,hv]
      split <;> simp [hw,hv]

def run (F : Word) (c : Config) (n : Nat) : Config :=
  iter (step .search (some (code spec)) F) c n

theorem run_add (F : Word) (c : Config) (m n : Nat) :
    run F c (m+n)=run F (run F c m) n := by unfold run;exact iter_add _ _ _ _

def drun (F : Word) (T n : Nat) : Config :=
  PCMListNative.run F (PCMDecisionTwin.cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) n

def srun (F : Word) (T n : Nat) : Config :=
  run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) n

def lift (T : Nat) (c : Config) : Config := PCMBoolWordFull.lift T c

theorem lift_step (F : Word) (T s x k l : Nat) (A B : List Nat)
    (hs:s<5) (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    step .search (some (code spec)) F (lift T (PCMDecisionTwin.cfg T s x k l A B))=
      lift T (step .decision (some (PCMDecisionTwin.code PCMListNative.spec)) F (PCMDecisionTwin.cfg T s x k l A B)) := by
  unfold lift
  rw [PCMBoolWordFull.lift_cfg,step_live _ _ _ _ _ _ _ _ _ _ (by change s<8;omega) hw hv,
    PCMDecisionTwin.step_live _ _ _ _ _ _ _ _ _ hs hw hv,PCMBoolWordFull.lift_cfg]
  simp [spec,action,hs,appendAction,PCMListNative.spec]

theorem mirror (F : Word) (T t : Nat) (pre:∀ j<t,(drun F T j).state<5) :
    srun F T t=lift T (drun F T t) := by
  induction t with
  | zero=>rfl
  | succ n ih=>
    have hi:=ih (fun j hj=>pre j (by omega))
    obtain ⟨s,h,k,l,A,B,he,hA,hB⟩:=PCMTwinEmbed.shape PCMListNative.spec F T 0 0 0 0 (zeroTape T) (zeroTape T) n (zero_good _) (zero_good _)
    change drun F T n=_ at he
    have hl:=pre n (by omega)
    rw [he] at hl
    change s<5 at hl
    change step .search (some (code spec)) F (srun F T n)=
      lift T (step .decision (some (PCMDecisionTwin.code PCMListNative.spec)) F (drun F T n))
    rw [hi,he]
    exact lift_step _ _ _ _ _ _ _ _ hl (read_good _ _ hA) (read_good _ _ hB)

theorem earliest (F : Word) (T t : Nat) (ht:5≤(drun F T t).state) :
    ∃ j≤t,srun F T j=lift T (drun F T t) := by
  let E:=fun j=>5≤(drun F T j).state
  have he:∃ j,E j:=⟨t,ht⟩
  let j:=Nat.find he
  have hj:j≤t:=Nat.find_min' he ht
  have hJ:E j:=Nat.find_spec he
  have pre:∀ i<j,(drun F T i).state<5:=by
    intro i hi
    have hn:=Nat.find_min he hi
    dsimp [E] at hn;omega
  have hf:drun F T t=drun F T j:=by
    unfold drun PCMListNative.run
    rw [show t=j+(t-j) by omega,iter_add]
    change iter (step .decision (some (PCMDecisionTwin.code PCMListNative.spec)) F) (drun F T j) (t-j)=_
    generalize t-j=k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iter,ih];exact terminal_frozen hJ
  exact ⟨j,hj,by rw [hf];exact mirror F T j pre⟩

theorem drain_step (F : Word) (T m i : Nat) (hi:i<m) (hT:m+1<T) (out : Word) :
    run F (cfg T 7 (F.length+1) 0 (i+1) (tape T (m+1)) (tape T m) out) 1=
      cfg T 7 (F.length+1) 0 (i+2) (tape T (m+1)) (tape T m) (out++[true]) := by
  simp only [run,iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega))]
  have hv:(tape T m).getD (i+1) 0=1:=by rw [tape_read _ _ _ (by omega)];simp [show i+1≤m by omega]
  have he:(tape T m).set (i+1) 1=tape T m:=by
    have he:=set_same (tape T m) (i+1)
    rw [hv] at he
    exact he
  rw [hv]
  simp [spec,action,moveInput,moveHead,he,appendAction]

theorem drain_finish (F : Word) (T m : Nat) (hT:m+1<T) (out : Word) :
    run F (cfg T 7 (F.length+1) 0 (m+1) (tape T (m+1)) (tape T m) out) 1=
      cfg T 8 (F.length+1) 0 (m+1) (tape T (m+1)) (tape T m) (out++[true]) := by
  simp only [run,iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega)),
    PCMListNative.top_read T m (by omega)]
  have he:(tape T m).set (m+1) 0=tape T m:=by rw [←PCMListNative.top_read T m (by omega),set_same]
  simp [spec,action,moveInput,moveHead,he,appendAction]

theorem drain (F : Word) (T m i : Nat) (hT:m+1<T) (hi:i≤m) (out : Word) :
    run F (cfg T 7 (F.length+1) 0 (i+1) (tape T (m+1)) (tape T m) out) (m-i+1)=
      cfg T 8 (F.length+1) 0 (m+1) (tape T (m+1)) (tape T m) (out++List.replicate (m-i+1) true) := by
  induction h:m-i generalizing i out with
  | zero=>
    have he:i=m:=by omega
    subst i
    simpa using drain_finish F T m hT out
  | succ d ih=>
    rw [show d+1+1=1+(d+1) by omega,run_add,drain_step F T m i (by omega) hT out]
    have hh:=ih (i+1) (by omega) (out++[true]) (by omega)
    rw [show 1+(d+1)=d+1+1 by omega]
    simpa [Nat.add_assoc,List.replicate_succ,List.append_assoc] using hh

theorem emit_count (F : Word) (T m : Nat) (hT:m+1<T) :
    run F (cfg T 5 (F.length+1) 0 0 (tape T (m+1)) (tape T m) []) (m+2)=
      cfg T 8 (F.length+1) 0 (m+1) (tape T (m+1)) (tape T m) (mark (List.replicate m true)) := by
  rw [show m+2=1+(m+1) by omega,run_add]
  have hs:run F (cfg T 5 (F.length+1) 0 0 (tape T (m+1)) (tape T m) []) 1=
      cfg T 7 (F.length+1) 0 1 (tape T (m+1)) (tape T m) []:=by
    simp only [run,iter]
    rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega))]
    simp [spec,action,moveInput,moveHead,appendAction]
  rw [hs]
  have hd:=drain F T m 0 hT (by omega) []
  simpa [mark,List.replicate_add] using hd

theorem emit_reject (F : Word) (T x k l : Nat) (A B : List Nat) (hx:x≤F.length+1)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    run F (cfg T 6 x k l A B []) 1=cfg T 8 x k l A B (mark []) := by
  simp only [run,iter]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv]
  simp [spec,action,moveInput,moveHead,appendAction,mark,Nat.min_eq_right hx]

#print axioms mirror
#print axioms earliest
#print axioms emit_count
#print axioms emit_reject
end ATG.PaperII.PCMListCountNative
