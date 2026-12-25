import PaperIIIInterpreterActualSource
import PaperIIIInterpreterInitMemory

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector ATGPaperIIINativePlan
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open PaperI.Native PaperI.NativeFormula
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

def CmdHead (M : Model) (dst : Bool) (n T : M.Num) (W : M.Str) (k h : M.Num) : Prop :=
  (CmdRole M n T W k 0 ∧ BHead M n T W (cmdTime M k) (if dst then 1 else 0) h) ∨
  (CmdRole M n T W k 1 ∧ BHead M n T W (cmdTime M k) (if dst then 0 else 1) h)

def bHeadE (n T j h : E) :=
  add (add (add (numeral Bq) (numeral 2)) (add n (numeral 2))) (add (mul j (succ T)) h)
def cmdHeadPhysicalP (j : Nat) (n T k h : E) : P := cmdBitP n T k (bHeadE n T (numeral j) h)
def cmdHeadP (dst : Bool) (n T k h : E) : P :=
  or (and (cmdRoleP 0 n T k) (cmdHeadPhysicalP (if dst then 1 else 0) n T k h))
     (and (cmdRoleP 1 n T k) (cmdHeadPhysicalP (if dst then 0 else 1) n T k h))

theorem cmdHeadPhysical_sem (M : Model) (ns : NEnv M) (W : M.Str) (b j : Nat) (n T k h : E) :
    Eval M ns (fun _=>W) (cmdHeadPhysicalP j n T k h b) ↔
      BHead M (evalTerm M ns (fun _=>W) (n b)) (evalTerm M ns (fun _=>W) (T b)) W
        (cmdTime M (evalTerm M ns (fun _=>W) (k b))) j (evalTerm M ns (fun _=>W) (h b)) := by
  rw [cmdHeadPhysicalP,cmdBit_sem]
  simp only [CmdRead,BRead,BHead,bHeadE,add,mul,succ,numeral,evalTerm,evalNatTerm_generic,
    ATGPaperIIINativeCheckerLive.numValue_nv,headCol,headBaseM,one,ATGPaperIIIV0Arith.suc]

theorem cmdHead_sem (M : Model) (ns : NEnv M) (W : M.Str) (dst : Bool) (b : Nat) (n T k h : E) :
    Eval M ns (fun _=>W) (cmdHeadP dst n T k h b) ↔
      CmdHead M dst (evalTerm M ns (fun _=>W) (n b)) (evalTerm M ns (fun _=>W) (T b)) W
        (evalTerm M ns (fun _=>W) (k b)) (evalTerm M ns (fun _=>W) (h b)) := by
  simp only [cmdHeadP,PaperI.NativeFormula.and,PaperI.NativeFormula.or,Eval,cmdRole_sem,cmdHeadPhysical_sem,CmdHead]

theorem cmdHead_at_state (M : Model) (HV : Satisfies M V0.Axiom) (n T k h : M.Num) (W : M.Str)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (dst : Bool) (r m a : Nat) (hr : r<2) (hm : m<2) (ha : a<2)
    (H : BState M n T W (cmdTime M k) (state 0 0 r m a)) :
    CmdHead M dst n T W k h ↔ BHead M n T W (cmdTime M k) (if dst then 1-r else r) h := by
  unfold CmdHead
  rw [role_at_state M HV n T k W Shape r m a 0 hr hm ha (by decide) H,
    role_at_state M HV n T k W Shape r m a 1 hr hm ha (by decide) H]
  have hR:r=0∨r=1:=by omega
  rcases hR with rfl|rfl <;> cases dst <;> simp

theorem action_move_head (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k h : M.Num) (W : M.Str) (j u v : Nat) (hj:j<2) (hh:M.le h T)
    (Shape : LocalShape M (nv M Bq) n T (cmdTime M k) (BRead M n T W (cmdTime M k)))
    (row : Row) (A : WorkAction M n T W (cmdTime M k) (cmdTime M (suc M k)) u v row)
    (H : BHead M n T W (cmdTime M k) j h) :
    ∃ h', M.le h' T ∧ BHead M n T W (cmdTime M (suc M k)) j h' ∧
      Move M h h' (nv M (row.actions.getD (3+j) 0)) := by
  obtain ⟨p,hp,hp',p',hpNew,hpNew',hm,_⟩:=A.2.2 j hj
  have he:=head_unique M HV n T _ W Shape j hj h p hh hp H hp'
  subst p
  exact ⟨p',hpNew,hpNew',hm⟩

def srcMove (o : Nat) : Nat := if o<2 ∨ o=5 ∨ o=6 then 2 else if o=2 then 0 else 1
def dstMove (o : Nat) : Nat := if o=7 then 2 else if o=8 then 0 else 1

theorem command_src_move (o r m a u v : Nat) (hr:r<2) :
    (command o r m a u v).actions.getD (3+r) 0=srcMove o := by
  have hR:r=0∨r=1:=by omega
  rcases hR with rfl|rfl <;> simp [command,srcMove]

theorem command_dst_move (o r m a u v : Nat) (hr:r<2) :
    (command o r m a u v).actions.getD (3+(1-r)) 0=dstMove o := by
  have hR:r=0∨r=1:=by omega
  rcases hR with rfl|rfl <;> simp [command,dstMove]

/-- Exact head movement of logical source/destination: swap exchanges
    roles but moves neither physical tape. -/
def HeadStep (M : Model) (o : Nat) (p q p' q' : M.Num) : Prop :=
  if o=9 then p'=q ∧ q'=p
  else Move M p p' (nv M (srcMove o)) ∧ Move M q q' (nv M (dstMove o))

theorem actual_command_headstep (M : Model) (HV : Satisfies M V0.Axiom)
    (n T k p q : M.Num) (W : M.Str) (o : Nat) (A : SlotExec M n T W k o)
    (hp:M.le p T) (hq:M.le q T)
    (P : CmdHead M false n T W k p) (Q : CmdHead M true n T W k q) :
    ∃ p' q',M.le p' T ∧ M.le q' T ∧ CmdHead M false n T W (suc M k) p' ∧
      CmdHead M true n T W (suc M k) q' ∧ HeadStep M o p q p' q' := by
  let BF:=basic_facts M HV (fun _=>W)
  obtain ⟨Shape,Shape',r,m,a,u,v,hr,hm,ha,hu,hv,H,H',Act⟩:=A
  have hp0: BHead M n T W (cmdTime M k) r p :=
    (cmdHead_at_state M HV n T k p W Shape false r m a hr hm ha H).mp P
  have hq0: BHead M n T W (cmdTime M k) (1-r) q :=
    (cmdHead_at_state M HV n T k q W Shape true r m a hr hm ha H).mp Q
  obtain ⟨p',hp',hP',hpm⟩:=action_move_head M HV n T k p W r u v hr hp Shape _ Act hp0
  obtain ⟨q',hq',hQ',hqm⟩:=action_move_head M HV n T k q W (1-r) u v (by omega) hq Shape _ Act hq0
  rw [command_src_move _ _ _ _ _ _ hr] at hpm
  rw [command_dst_move _ _ _ _ _ _ hr] at hqm
  obtain ⟨hr',hm',ha'⟩:=flags_bounds o r m a u v hr hm ha
  rw [command_dest_exact] at H'
  by_cases ho:o=9
  · subst o
    have heP: p=p' := by
      change Move M p p' (nv M 1) at hpm
      rcases hpm with ⟨h,_⟩|⟨_,he⟩|⟨h,_⟩
      · exact False.elim (nv_ne BF 1 0 (by decide) h)
      · exact he
      · exact False.elim (nv_ne BF 1 2 (by decide) h)
    have heQ:q=q' := by
      change Move M q q' (nv M 1) at hqm
      rcases hqm with ⟨h,_⟩|⟨_,he⟩|⟨h,_⟩
      · exact False.elim (nv_ne BF 1 0 (by decide) h)
      · exact he
      · exact False.elim (nv_ne BF 1 2 (by decide) h)
    refine ⟨q',p',hq',hp',?_,?_,?_⟩
    · apply (cmdHead_at_state M HV n T _ q' W Shape' false _ _ _ hr' hm' ha' H').mpr
      exact hQ'
    · apply (cmdHead_at_state M HV n T _ p' W Shape' true _ _ _ hr' hm' ha' H').mpr
      have hEq:1-(roleNext 9 r)=r:=by simp [roleNext];omega
      rw [hEq];exact hP'
    · simp [HeadStep,heP,heQ]
  · refine ⟨p',q',hp',hq',?_,?_,?_⟩
    · apply (cmdHead_at_state M HV n T _ p' W Shape' false _ _ _ hr' hm' ha' H').mpr
      simpa [roleNext,ho] using hP'
    · apply (cmdHead_at_state M HV n T _ q' W Shape' true _ _ _ hr' hm' ha' H').mpr
      simpa [roleNext,ho] using hQ'
    · simp [HeadStep,ho,hpm,hqm]

#print axioms cmdHeadPhysical_sem
#print axioms cmdHead_sem
#print axioms cmdHead_at_state
#print axioms action_move_head
#print axioms command_src_move
#print axioms command_dst_move
#print axioms actual_command_headstep
end ATGPaperIIIInterpreterSchedule
