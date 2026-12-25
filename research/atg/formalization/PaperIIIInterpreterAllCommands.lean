import PaperIIIInterpreterCommandCheckpoint

namespace ATGPaperIIIInterpreterAllCommands
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanBlock
open ATGPaperIIINativeSelector ATGPaperIIINativePlan
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterInstruction ATGPaperIIIInterpreterRuleStep
open ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterChronology ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIINativeCheckerLive
set_option linter.unusedSimpArgs false

theorem first_checkpoint (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (E W F : M.Str)
    (V : BView M n T E W F) (hT : strict M M.zero T) :
    BCheckpoint M n T W (commandTime M M.zero 0) (state 0 0 0 0 0) ∧
      SameWork M n T W M.zero (commandTime M M.zero 0) := by
  let BF:=basic_facts M HV (fun _=>W)
  obtain ⟨a,u,v,ha,hu,hv,RS⟩:=B_live_row M HV E W F V.code V.rank n T M.zero 0 (by decide)
    (V.live _ hT 0 (by decide) V.initial.1)
  obtain ⟨h,hh,hB,hSym,h0,h1,hD,hI,hW,hO⟩:=RS
  have he:=input_unique M HV n T M.zero W (V.shape _ hT.1) h M.zero hh (BF.B9 _) hB V.initial.2
  subst h
  have hae : a=0 := (numeral_eq BF a 0).mp (symbol_left M BF n F _ hSym)
  subst a
  have RS' : RuleStep M (nv M Bq) (nv M (width Bq)) n T M.zero F W 0 u v ⟨0,[u,v,2,1,1,0]⟩ :=
    ⟨_,hh,hB,hSym,h0,h1,hD,hI,hW,hO⟩
  obtain ⟨h',hh',hhB,hMv⟩:=hI
  have hs : strict M M.zero (suc M n) := ⟨BF.B9 _,(BF.B1 _).symm⟩
  have hEq := input_act_right M BF HV (fun _=>W) _ _ _ hs hMv
  have hC : BCheckpoint M n T W (suc M M.zero) 0 := ⟨hD,hEq ▸ hhB⟩
  have hSame := no_work_step M HV n T M.zero W F (V.shape _ hT.1)
    (V.shape _ (suc_le_of_strict BF _ _ hT)) 0 u v 0 RS'
  rw [command_time_zero M HV (fun _=>W),BF.B5]
  exact ⟨hC,hSame⟩

theorem command_dest_valid (o r m a u v : Nat) (hr : r<2) (hm : m<2) (ha : a<2) :
    ∃ r' m' a',r'<2 ∧ m'<2 ∧ a'<2 ∧ (command o r m a u v).dest=state 0 0 r' m' a' := by
  let r':=if o=9 then 1-r else r
  let m':=if o=3 then 1 else if o=4 then 0 else m
  let a':=if o=3 then 0 else if o=4 then 1 else if o=6 then foldBit m a (tritBit (if r=0 then u else v)) else a
  have hR : r'<2 := by unfold r';split <;> omega
  have hM : m'<2 := by unfold m';split <;> first | omega | (split <;> omega)
  have hF : foldBit m a (tritBit (if r=0 then u else v))<2 := by
    unfold foldBit tritBit
    split <;> split <;> split <;> (try simp only [Nat.mul_zero,Nat.mul_one]) <;> omega
  have hA : a'<2 := by unfold a';split <;> first | omega | (split <;> first | omega | (split <;> omega))
  exact ⟨r',m',a',hR,hM,hA,rfl⟩

def cmdTimeE (j : E) : E := succ (mul (numeral 96) j)
def cmdStrideE (n T : E) : E :=
  add (add (add (add (add (numeral Bq) (numeral 2)) (add n (numeral 2)))
    (mul (numeral 2) (succ T))) (mul (numeral 4) (succ T))) (mul (numeral 2) (succ T))
def cmdBaseE (j n T : E) : E :=
  add (mul (add (numeral Bq) (numeral 2)) (numeral (width Bq))) (mul (cmdTimeE j) (cmdStrideE n T))
def cmdStateE (r m a : E) : E := mul (numeral 1536) (add r (mul (numeral 2) (add m (mul (numeral 2) a))))

/-- A literal bounded invariant, free number j,n,T; string zero W. -/
def checkpointGood : Formula :=
  (existsN one fun r=>existsN one fun m=>existsN one fun a=>
    and (bit (add (cmdBaseE (free 0) (free 1) (free 2)) (cmdStateE r m a)) 0)
      (bit (add (cmdBaseE (free 0) (free 1) (free 2))
        (add (add (numeral Bq) (numeral 2)) (cmdTimeE (free 0)))) 0)) 0

set_option maxRecDepth 4000 in
theorem checkpoint_good_sem (M : Model) (HV : Satisfies M V0.Axiom) (n T j : M.Num) (W : M.Str) :
    Eval M (push j (pairEnv n T)) (fun _=>W) checkpointGood ↔
      ∃ r m a : Nat,r<2 ∧ m<2 ∧ a<2 ∧ BCheckpoint M n T W (commandTime M j 0) (state 0 0 r m a) := by
  let BF:=basic_facts M HV (fun _=>W)
  simp only [checkpointGood,cmdBaseE,cmdStateE,cmdStrideE,cmdTimeE,existsN,bit,PaperI.NativeFormula.and,
    add,mul,succ,one,numeral,free,Eval,evalTerm,push,pairEnv,evalNatTerm_generic,
    Nat.one_ne_zero,if_true,if_false,numValue_nv]
  have hb : ∀ r m a : Nat,
      M.mul (nv M 1536) (M.add (nv M r) (M.mul (nv M 2) (M.add (nv M m) (M.mul (nv M 2) (nv M a)))))=nv M (state 0 0 r m a) := by
    intro r m a
    simp only [nv_mul BF,nv_add BF]
    congr 1
    unfold state;omega
  constructor
  · rintro ⟨r,hr,m,hm,a,ha,hS,hI⟩
    rw [←nv_one BF HV (fun _=>W)] at hr hm ha
    obtain ⟨R,hR,rfl⟩:=numeral_exhaust BF r 1 hr
    obtain ⟨N,hN,rfl⟩:=numeral_exhaust BF m 1 hm
    obtain ⟨A,hA,rfl⟩:=numeral_exhaust BF a 1 ha
    rw [hb] at hS
    refine ⟨R,N,A,by omega,by omega,by omega,?_⟩
    simpa only [BCheckpoint,BState,BInput,BRead,RowRead,baseM,rankSizeM,rowSizeM,headBaseM,inCol,
      command_time_zero M HV (fun _=>W),suc] using And.intro hS hI
  · rintro ⟨r,m,a,hr,hm,ha,hS,hI⟩
    rw [←nv_one BF HV (fun _=>W)]
    refine ⟨nv M r,nv_le BF _ _ (by omega),nv M m,nv_le BF _ _ (by omega),nv M a,nv_le BF _ _ (by omega),?_,?_⟩
    · rw [hb]
      simpa only [BState,BRead,RowRead,baseM,rankSizeM,rowSizeM,headBaseM,
        command_time_zero M HV (fun _=>W),suc,←nv_one BF HV (fun _=>W)] using hS
    · simpa only [BInput,BRead,RowRead,baseM,rankSizeM,rowSizeM,headBaseM,inCol,
        command_time_zero M HV (fun _=>W),suc,←nv_one BF HV (fun _=>W)] using hI

/-- Bounded induction on a literal formula, not on existence of future rows:
    every actual command checkpoint has phase0/buffer0 and true input head. -/
theorem all_command_checkpoints (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (E W F : M.Str)
    (V : BView M n T E W F) (J : M.Num)
    (hn : M.le (M.mul (nv M 96) J) n) (hT : M.le (suc M (M.mul (nv M 96) J)) T) :
    ∀ j,M.le j J→∃ r m a : Nat,r<2 ∧ m<2 ∧ a<2 ∧ BCheckpoint M n T W (commandTime M j 0) (state 0 0 r m a) := by
  let BF:=basic_facts M HV (fun _=>W)
  intro j hj
  apply (checkpoint_good_sem M HV n T j W).mp
  apply bounded_induction BF HV checkpointGood (pairEnv n T) (fun _=>W) j
  · apply (checkpoint_good_sem M HV n T M.zero W).mpr
    have ht : strict M M.zero T := strict_le_trans BF HV (fun _=>W) _ _ _
      ⟨BF.B9 _,(BF.B1 _).symm⟩ hT
    exact ⟨0,0,0,by decide,by decide,by decide,(first_checkpoint M HV n T E W F V ht).1⟩
  · intro t ht hPrev
    obtain ⟨r,m,a,hr,hm,ha,H⟩:=(checkpoint_good_sem M HV n T t W).mp hPrev
    have hlt := strict_le_trans BF HV (fun _=>W) _ _ _ ht hj
    obtain ⟨u,v,_,_,hC,_⟩:=B_command_checkpoint M HV n T E W F V t J hlt hn hT r m a hr hm ha H
    obtain ⟨R,N,A,hR,hN,hA,he⟩:=command_dest_valid (opcodeAt M F t) r m a u v hr hm ha
    rw [he,command_time_end M HV (fun _=>W)] at hC
    exact (checkpoint_good_sem M HV n T (suc M t) W).mpr ⟨R,N,A,hR,hN,hA,hC⟩

end ATGPaperIIIInterpreterAllCommands
#print axioms ATGPaperIIIInterpreterAllCommands.first_checkpoint
#print axioms ATGPaperIIIInterpreterAllCommands.command_dest_valid
#print axioms ATGPaperIIIInterpreterAllCommands.checkpoint_good_sem
#print axioms ATGPaperIIIInterpreterAllCommands.all_command_checkpoints
