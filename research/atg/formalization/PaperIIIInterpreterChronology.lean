import PaperIIIInterpreterMemory

namespace ATGPaperIIIInterpreterChronology
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIIGenericScanBlock ATGPaperIIINativeSelector ATGPaperIIINativeRuleLookup ATGPaperIIINativePlan
open ATGPaperIIINativeCheckerLive ATGPaperIIIInterpreterLive ATGPaperIIIInterpreterCode
open ATGPaperIIIInterpreterRuleStep ATGPaperIIIInterpreterInstruction ATGPaperIIIInterpreterMemory
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

structure BView (M : Model) (n T : M.Num) (E W F : M.Str) : Prop where
  code : FixedBits M E BMarked
  rank : RankBits M W Bq
  shape : ∀ i,M.le i T→LocalShape M (nv M Bq) n T i (BRead M n T W i)
  live : ∀ i,strict M i T→∀ c : Nat,c<Bq→BState M n T W i c→
    LiveSem M (nv M Bq) (nv M (width Bq)) n T i (nv M c) E W F
  initial : BCheckpoint M n T W M.zero 0

theorem B_view (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (E W F : M.Str)
    (hE : FixedBits M E BMarked)
    (H : Eval M (env (nv M Bq) (nv M (width Bq)) n T) (strings E W F) (validNativeTraceFormula .search)) :
    BView M n T E W F := by
  let BF:=basic_facts M HV (strings E W F)
  have HR := (renameSformula_eval M (fun _=>1) rankFormula _ _).mp H.1.1
  have hrank : Eval M (pairEnv (nv M Bq) (nv M (width Bq))) (fun _=>W) rankFormula := by
    apply (formula_local rankFormula rankFormula_scoped
      (n:=env (nv M Bq) (nv M (width Bq)) n T)
      (s:=strings E W F ∘ fun _=>1) (n':=pairEnv (nv M Bq) (nv M (width Bq))) (s':=fun _=>W) ?_ ?_).mp HR
    · intro i hi
      have e:i=0∨i=1 := by omega
      rcases e with rfl|rfl <;> rfl
    · intro i hi;rfl
  obtain ⟨hShape,hLive⟩:=dynamic_full_view M HV _ _ n T E W F H.2
  have hv:=dynamic_rows_view M HV _ _ n T E W F H.2
  exact ⟨hE,rank_model_bits M HV Bq W hrank,hShape,
    fun i hi c hc hbit=>hLive i hi _ (nv_strict BF _ _ hc) hbit,⟨hv.initState,hv.initHead⟩⟩

/-- The actual B rule at a raw-data input bit, identified by one-hot input
    uniqueness. No assumption of the work symbols: extract both actual
    trits from the supplied checked W. -/
theorem B_data_rule (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (E W F : M.Str)
    (V : BView M n T E W F) (z : M.Num) (hz : strict M z n)
    (hi : strict M (suc M z) T) (c : Nat) (hc : c<Bq)
    (H : BCheckpoint M n T W (suc M z) c) :
    ∃ u v : Nat,u<3 ∧ v<3 ∧
      RuleStep M (nv M Bq) (nv M (width Bq)) n T (suc M z) F W
        (if readBit M F z then 2 else 1) u v (BRow c (if readBit M F z then 2 else 1) u v) := by
  classical
  let BF:=basic_facts M HV (strings E W F)
  obtain ⟨a,u,v,ha,hu,hv,RS⟩:=B_live_row M HV E W F V.code V.rank n T (suc M z) c hc (V.live _ hi c hc H.1)
  obtain ⟨h,hh,hb,hs,h0,h1,hD,hI,hW,hOut⟩:=RS
  have hEq := input_unique M HV n T (suc M z) W (V.shape _ hi.1) h (suc M z) hh
      (suc_le_suc BF _ _ hz.1) hb H.2
  subst h
  have hA : a=(if readBit M F z then 2 else 1) := by
    rcases symbol_data M BF n z F _ hz hs with ⟨hn,he⟩|⟨hb,he⟩
    · rw [←nv_one BF HV (strings E W F)] at he
      have h := (numeral_eq BF a 1).mp he
      simp [readBit,hn,h]
    · have h := (numeral_eq BF a 2).mp he
      simp [readBit,hb,h]
  subst a
  exact ⟨u,v,hu,hv,_,hh,hb,hs,h0,h1,hD,hI,hW,hOut⟩

theorem rule_checkpoint (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (W F : M.Str)
    (z : M.Num) (hz : strict M z n) (hi : strict M (suc M z) T)
    (S : LocalShape M (nv M Bq) n T (suc M z) (BRead M n T W (suc M z)))
    (c a u v : Nat) (H : BCheckpoint M n T W (suc M z) c) (row : Row)
    (RS : RuleStep M (nv M Bq) (nv M (width Bq)) n T (suc M z) F W a u v row)
    (hMove : row.actions.getD 2 0=2) :
    BCheckpoint M n T W (suc M (suc M z)) row.dest := by
  let BF:=basic_facts M HV (fun _=>W)
  obtain ⟨h,hh,hb,hs,h0,h1,hD,⟨h',hh',hhB,hMv⟩,hW,hO⟩:=RS
  have he := input_unique M HV n T (suc M z) W S h (suc M z) hh (suc_le_suc BF _ _ hz.1) hb H.2
  subst h
  have hhS : strict M (suc M z) (suc M n) := ⟨suc_le_suc BF _ _ hz.1,fun he=>hz.2 (BF.B2 _ _ he)⟩
  rw [hMove] at hMv
  have hEq:=input_act_right M BF HV (fun _=>W) _ _ _ hhS hMv
  exact ⟨hD,hEq ▸ hhB⟩

def rawCommand (M : Model) (j : M.Num) (k : Nat) := M.add (M.mul (nv M 96) j) (nv M k)
def commandTime (M : Model) (j : M.Num) (k : Nat) := suc M (rawCommand M j k)

theorem command_time_next (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (j : M.Num) (k : Nat) :
    commandTime M j (k+1)=suc M (commandTime M j k) := by
  let BF:=basic_facts M HV s
  unfold commandTime rawCommand
  rw [nv_suc (M:=M) k,BF.B4]

theorem raw_command_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (j J : M.Num)
    (hj : strict M j J) (k : Nat) (hk : k<96) :
    strict M (rawCommand M j k) (M.mul (nv M 96) J) := by
  let BF:=basic_facts M HV s
  unfold rawCommand
  rw [mul_comm BF HV s (nv M 96) j,mul_comm BF HV s (nv M 96) J]
  have h:=rect_inside BF HV s j j (nv M k) 96 (le_refl BF _) (nv_strict BF _ _ hk)
  exact strict_le_trans BF HV s _ _ _ h (scale_mono BF HV s _ _ 96 (suc_le_of_strict BF _ _ hj))

theorem command_bounds (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (j J n T : M.Num)
    (hj : strict M j J) (hn : M.le (M.mul (nv M 96) J) n)
    (hT : M.le (suc M (M.mul (nv M 96) J)) T) (k : Nat) (hk : k<96) :
    strict M (rawCommand M j k) n ∧ strict M (commandTime M j k) T := by
  let BF:=basic_facts M HV s
  have h:=raw_command_bound M HV s j J hj k hk
  refine ⟨strict_le_trans BF HV s _ _ _ h hn,?_⟩
  exact strict_le_trans BF HV s _ _ _ ⟨suc_le_suc BF _ _ h.1,fun he=>h.2 (BF.B2 _ _ he)⟩ hT

noncomputable def commandBits (M : Model) (F : M.Str) (j : M.Num) :=
  fun k=>readBit M F (rawCommand M j k)

/-- Actual finite chronology of the 95 noncommit raw steps, preserving
    all work cells and both head flags from the initial command checkpoint. -/
theorem before_commit (M : Model) (HV : Satisfies M V0.Axiom) (n T : M.Num) (E W F : M.Str)
    (V : BView M n T E W F) (j J : M.Num) (hj : strict M j J)
    (hn : M.le (M.mul (nv M 96) J) n) (hT : M.le (suc M (M.mul (nv M 96) J)) T)
    (r m a : Nat) (hr : r<2) (hm : m<2) (ha : a<2)
    (H : BCheckpoint M n T W (commandTime M j 0) (state 0 0 r m a)) :
    ∀ k≤95, BCheckpoint M n T W (commandTime M j k) (state k (buffer (commandBits M F j) k) r m a) ∧
      SameWork M n T W (commandTime M j 0) (commandTime M j k) := by
  let BF:=basic_facts M HV (strings E W F)
  intro k
  induction k with
  | zero=>intro _;exact ⟨H,sameWork_refl _ _ _ _ _⟩
  | succ k ih=>
    intro hk
    have hK : k<95 := by omega
    obtain ⟨hC,hWork⟩:=ih (by omega)
    obtain ⟨hz,hi⟩:=command_bounds M HV (strings E W F) j J n T hj hn hT k (by omega)
    let c:=state k (buffer (commandBits M F j) k) r m a
    have hc:=state_bound k (buffer (commandBits M F j) k) r m a (by omega) (buffer_bound (commandBits M F j) k) hr hm ha
    obtain ⟨u,v,hu,hv,RS⟩:=B_data_rule M HV n T E W F V (rawCommand M j k) hz hi c hc hC
    have hrow := phase_state_step (commandBits M F j) r m a k u v hr hm ha hK
    change BRow c (if readBit M F (rawCommand M j k) then 2 else 1) u v= _ at hrow
    rw [hrow] at RS
    have hC' := rule_checkpoint M HV n T W F (rawCommand M j k) hz hi (V.shape _ hi.1)
      c _ u v hC _ RS rfl
    have hWork' := no_work_step M HV n T (commandTime M j k) W F (V.shape _ hi.1)
      (V.shape _ (suc_le_of_strict BF _ _ hi)) _ u v _ RS
    rw [command_time_next M HV (strings E W F)]
    exact ⟨hC',sameWork_trans M n T W _ _ _ hWork hWork'⟩

end ATGPaperIIIInterpreterChronology
#print axioms ATGPaperIIIInterpreterChronology.B_view
#print axioms ATGPaperIIIInterpreterChronology.B_data_rule
#print axioms ATGPaperIIIInterpreterChronology.rule_checkpoint
#print axioms ATGPaperIIIInterpreterChronology.command_time_next
#print axioms ATGPaperIIIInterpreterChronology.raw_command_bound
#print axioms ATGPaperIIIInterpreterChronology.command_bounds
#print axioms ATGPaperIIIInterpreterChronology.before_commit
