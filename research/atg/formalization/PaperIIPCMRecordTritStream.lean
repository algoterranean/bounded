import PaperIIPCMRecordTapeCells
import PaperIIPCMStreaming
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordTritStream
open PaperI.Native PCMKernelClosure PCMStreaming PCMRecordTapeCells PCMRecordLocal
open PCMIdentity (cfg)
open PCMCutoff (iter iter_add)

def next (s:Nat) (b:Bool):Nat:=if s=0 then if b then 2 else 1 else 0
def flag (s:Nat) (b:Bool):Word:=if s=2 && b then [false] else []
def badFlags (s:Nat):Word→Word
  | []=>if s=0 then [] else [false]
  | b::w=>flag s b++badFlags (next s b) w

def action (s a:Nat):PCMStreaming.Action :=
  if s=3 then ⟨4,1,2⟩ else
  if a=0 then ⟨0,2,0⟩ else
  if a=3 then if s=0 then ⟨4,1,2⟩ else ⟨3,1,1⟩ else
  ⟨next s (a=2),2,if s=2 && a=2 then 1 else 0⟩

def spec:PCMStreaming.Spec where
  q:=4
  pos:=by decide
  action:=action
  legal:=by
    intro s a hs ha
    interval_cases s <;> interval_cases a <;> decide

theorem start (F:Word) (T:Nat):
    step .search (some (code spec)) F (cfg T 0 0 [])=cfg T 0 1 [] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction]

theorem data_step (s:Nat) (hs:s<3) (pre rest:Word) (b:Bool) (T:Nat) (out:Word):
    step .search (some (code spec)) (pre++b::rest) (cfg T s (pre.length+1) out)=
      cfg T (next s b) (pre.length+2) (out++flag s b) := by
  rw [step_live _ _ _ _ _ _ (by change s<4;omega),PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++b::rest).length+1:=by simp
  interval_cases s <;> cases b <;>
    simp [spec,action,next,flag,bitNat,moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem finish (s:Nat) (hs:s<3) (F:Word) (T:Nat) (out:Word):
    iter (step .search (some (code spec)) F) (cfg T s (F.length+1) out) 2 =
      cfg T 4 (F.length+1) (out++mark (badFlags s [])) := by
  rw [show (2:Nat)=1+1 by decide,iter,show (1:Nat)=0+1 by decide,iter,iter]
  have h1:inputSymbol F (F.length+1)=3:=by simp [inputSymbol]
  have hstop (o:Word):step .search (some (code spec)) F (cfg T 3 (F.length+1) o)=
      cfg T 4 (F.length+1) (o++[true]) := by
    rw [step_live _ _ _ _ _ _ (by decide)]
    simp [spec,action,moveInput,moveHead,appendAction]
  interval_cases s
  · have hz:step .search (some (code spec)) F (cfg T 0 (F.length+1) out)=
        cfg T 4 (F.length+1) (out++[true]) := by
      rw [step_live _ _ _ _ _ _ (by decide),h1]
      simp [spec,action,moveInput,moveHead,appendAction]
    rw [hz,terminal_frozen (by change 4≤4;omega : (code spec).q≤(cfg T 4 (F.length+1) (out++[true])).state)]
    rfl
  · have hz:step .search (some (code spec)) F (cfg T 1 (F.length+1) out)=
        cfg T 3 (F.length+1) (out++[false]) := by
      rw [step_live _ _ _ _ _ _ (by decide),h1]
      simp [spec,action,moveInput,moveHead,appendAction]
    rw [hz,hstop]
    simp [badFlags,mark,List.append_assoc]
  · have hz:step .search (some (code spec)) F (cfg T 2 (F.length+1) out)=
        cfg T 3 (F.length+1) (out++[false]) := by
      rw [step_live _ _ _ _ _ _ (by decide),h1]
      simp [spec,action,moveInput,moveHead,appendAction]
    rw [hz,hstop]
    simp [badFlags,mark,List.append_assoc]

theorem next_bound (s:Nat) (b:Bool):next s b<3 := by
  unfold next
  split <;> cases b <;> decide

theorem scan (s:Nat) (hs:s<3) (pre w:Word) (T:Nat) (out:Word):
    iter (step .search (some (code spec)) (pre++w)) (cfg T s (pre.length+1) out) (w.length+2)=
      cfg T 4 ((pre++w).length+1) (out++mark (badFlags s w)) := by
  induction w generalizing pre s out with
  | nil=>simpa using finish s hs pre T out
  | cons b w ih=>
    rw [show (b::w).length+2=1+(w.length+2) by simp;omega,iter_add]
    change iter _ (step .search (some (code spec)) (pre++b::w) (cfg T s (pre.length+1) out)) (w.length+2)=_
    rw [data_step _ hs]
    have hh:=ih (next s b) (next_bound _ _) (pre++[b]) (out++flag s b)
    rw [show pre++[b]++w=pre++b::w by simp,show (pre++[b]).length+1=pre.length+2 by simp] at hh
    rw [hh]
    simp [badFlags,mark,List.append_assoc]

theorem badFlags_rep : WRep (badFlags 0) := by
  refine ⟨routine spec 1,?_⟩
  intro F
  apply routine_correct spec 1 F (badFlags 0 F) (F.length+3) (F.length+1)
  · change F.length+3≤(F.length+2)^2
    rw [pow_two]
    have h:=Nat.mul_le_mul_left (F.length+2) (show 2≤F.length+2 by omega)
    omega
  · rw [show F.length+3=1+(F.length+2) by omega,iter_add]
    change iter _ (step .search (some (code spec)) F (cfg _ 0 0 [])) (F.length+2)=_
    rw [start]
    simpa using scan 0 (by decide) [] F _ []

def tritsOK (w:Word):Bool:=badFlags 0 w==[]

theorem tritsOK_rep : BRep tritsOK:=
  PCMBooleanComp.boolComp (eqConst []) (badFlags 0) (eqConst_rep []) badFlags_rep

theorem flat_good (xs:List Nat) (h:∀ a∈xs,a<3):badFlags 0 (flatTrit xs)=[] := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have ha:=h a (by simp)
    have ht:=ih (fun b hb=>h b (by simp [hb]))
    have he:a=0∨a=1∨a=2:=by omega
    rcases he with he|he|he <;> subst a <;>
      change badFlags 0 (beBits 2 _++flatTrit xs)=[] <;>
      simp [show beBits 2 0=[false,false] by decide,show beBits 2 1=[false,true] by decide,
        show beBits 2 2=[true,false] by decide,badFlags,flag,next,ht]

theorem tritsOK_exact (w:Word):
    tritsOK w=true ↔ ∃ xs:List Nat,(∀ a∈xs,a<3) ∧ flatTrit xs=w := by
  constructor
  · intro h
    have hh:badFlags 0 w=[]:=beq_iff_eq.mp h
    induction w using List.twoStepInduction with
    | nil=>exact ⟨[],by simp,rfl⟩
    | singleton b=>cases b <;> simp [badFlags,flag,next] at hh
    | cons_cons b c w ih=>
      cases b <;> cases c
      · have ht:badFlags 0 w=[]:=by simpa [badFlags,flag,next] using hh
        obtain ⟨xs,hx,rfl⟩:=ih (beq_iff_eq.mpr ht) ht
        refine ⟨0::xs,?_,rfl⟩
        intro a hm
        rcases List.mem_cons.mp hm with rfl|hm
        · decide
        · exact hx _ hm
      · have ht:badFlags 0 w=[]:=by simpa [badFlags,flag,next] using hh
        obtain ⟨xs,hx,rfl⟩:=ih (beq_iff_eq.mpr ht) ht
        refine ⟨1::xs,?_,rfl⟩
        intro a hm
        rcases List.mem_cons.mp hm with rfl|hm
        · decide
        · exact hx _ hm
      · have ht:badFlags 0 w=[]:=by simpa [badFlags,flag,next] using hh
        obtain ⟨xs,hx,rfl⟩:=ih (beq_iff_eq.mpr ht) ht
        refine ⟨2::xs,?_,rfl⟩
        intro a hm
        rcases List.mem_cons.mp hm with rfl|hm
        · decide
        · exact hx _ hm
      · simp [badFlags,flag,next] at hh
  · rintro ⟨xs,hx,rfl⟩
    exact beq_iff_eq.mpr (flat_good xs hx)

end ATG.PaperII.PCMRecordTritStream

#print axioms ATG.PaperII.PCMRecordTritStream.start
#print axioms ATG.PaperII.PCMRecordTritStream.data_step
#print axioms ATG.PaperII.PCMRecordTritStream.finish
#print axioms ATG.PaperII.PCMRecordTritStream.next_bound
#print axioms ATG.PaperII.PCMRecordTritStream.scan
#print axioms ATG.PaperII.PCMRecordTritStream.badFlags_rep
#print axioms ATG.PaperII.PCMRecordTritStream.tritsOK_rep
#print axioms ATG.PaperII.PCMRecordTritStream.flat_good
#print axioms ATG.PaperII.PCMRecordTritStream.tritsOK_exact
