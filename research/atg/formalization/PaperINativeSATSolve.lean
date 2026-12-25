import PaperINativeSATClauseRun
import PaperINativeSATUniform
import PaperINativeSATEnumeration
import PaperIIStandardNativeDecision

/-! Actual native exhaustive SAT correctness for the literal encoded
CNFs. The well-founded measure is the number of remaining assignments.
Both verdicts are genuine terminal states and the witness elapsed time
is uniform in the choice of physical tape capacity. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATSolve
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATCarry
open PaperI.NativeSATClauseRun PaperI.NativeSATUniform PaperI.NativeSATEnumeration
open ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMCutoff (iter iter_add iter_chain)
open ATG.PaperII
open scoped Classical

def FutureSat (f : CNF) (a : Bits) : Prop :=
  ∃ b : Bits,b.length=a.length∧bitsValue a≤bitsValue b∧assignmentTrue b f=true

theorem future_now (f : CNF) (a : Bits) (h:assignmentTrue a f=true) : FutureSat f a :=
  ⟨a,rfl,le_rfl,h⟩

theorem future_next (f : CNF) (a b : Bits) (h:nextBits a=some b)
    (hfalse:assignmentTrue a f=false) : FutureSat f a↔FutureSat f b := by
  have hl:=nextBits_length h
  have hv:=next_some_value h
  constructor
  · rintro ⟨c,hc,hv',htrue⟩
    have hne : bitsValue a≠bitsValue c := by
      intro hh
      have he:=bitsValue_inj a c hc.symm hh
      rw [←he,hfalse] at htrue
      contradiction
    exact ⟨c,hc.trans hl.symm,by omega,htrue⟩
  · rintro ⟨c,hc,hv',htrue⟩
    exact ⟨c,hc.trans hl,by omega,htrue⟩

theorem future_none (f : CNF) (a : Bits) (h:nextBits a=none)
    (hfalse:assignmentTrue a f=false) : ¬FutureSat f a := by
  rintro ⟨b,hl,hv,htrue⟩
  have hm:=next_none_max a h
  have hbound:=bitsValue_bound b
  rw [hl,←hm] at hbound
  have he:=bitsValue_inj a b hl.symm (by omega)
  rw [←he,hfalse] at htrue
  contradiction

theorem namesFit_length {a b : Bits} {f : CNF} (h:namesFit a f) (hl:b.length=a.length) :
    namesFit b f := by intro c hc l hlit;rw [hl];exact h c hc l hlit

theorem exhaustive_search_uniform (f : CNF) (a : Bits) (hfit:namesFit a f) :
    ∃ t,∀ T,(iter (step .decision (some nativeCode) (formulaBits f))
      (cfg T (base 0) 1 0 (tapeWord T a)) t).state=
        (if FutureSat f a then yes else no) := by
  classical
  generalize hm : 2^a.length-bitsValue a=m
  induction m using Nat.strong_induction_on generalizing a with
  | h m ih=>
    obtain ⟨t,h,ht⟩:=trial_scan_uniform [] 0 a f (by decide) hfit
    simp only [List.nil_append,List.length_nil,Nat.zero_add] at ht
    by_cases ha:assignmentTrue a f=true
    · have hf:=future_now f a ha
      refine ⟨t,fun T=>?_⟩
      have hr:=ht T
      simp only [ha,if_pos rfl] at hr
      rw [hr,if_pos hf]
      rfl
    · have hfalse : assignmentTrue a f=false := Bool.eq_false_of_not_eq_true ha
      cases hn:nextBits a with
      | none=>
        have hnf:=future_none f a hn hfalse
        have hh : h≤(formulaBits f).length+1 := by
          have hr:=ht 0
          simp only [hfalse,Bool.false_eq_true,if_false] at hr
          exact hr.1
        obtain ⟨u,hu⟩:=carry_failure_uniform h (formulaBits f) [] a hh hn
        refine ⟨t+u,fun T=>?_⟩
        have hr:=ht T
        simp only [hfalse,Bool.false_eq_true,if_false] at hr
        rw [iter_add,hr.2,if_neg hnf]
        simpa using hu T
      | some b=>
        have hh : h≤(formulaBits f).length+1 := by
          have hr:=ht 0
          simp only [hfalse,Bool.false_eq_true,if_false] at hr
          exact hr.1
        have hv:=next_some_value hn
        have hl:=nextBits_length hn
        have hb:=bitsValue_bound b
        rw [hl] at hb
        have hlt:2^b.length-bitsValue b<m := by rw [hl];omega
        obtain ⟨u,hu⟩:=carry_success_uniform h (formulaBits f) [] a b hh hn
        obtain ⟨v,hv'⟩:=ih _ hlt b (namesFit_length hfit hl) rfl
        refine ⟨t+(u+v),fun T=>?_⟩
        have hr:=ht T
        simp only [hfalse,Bool.false_eq_true,if_false] at hr
        rw [iter_add,hr.2,iter_add]
        have hc:=hu T
        simp only [List.nil_append,List.length_nil,Nat.zero_add] at hc
        rw [hc,hv' T]
        exact if_congr (future_next f a b hn hfalse).symm rfl rfl

theorem formula_namesFit (f : CNF) (a : Bits) (h:a.length=(formulaBits f).length) : namesFit a f := by
  intro c hc l hl
  have hi:=Selector.literal_lt_width hc hl
  have hw:=RawParser.formulaWidth_bound f
  change formulaWidth f+1≤(formulaBits f++[true]).length at hw
  simp only [List.length_append,List.length_singleton] at hw
  omega

def PaddedSAT (f : CNF) : Prop :=
  ∃ a : Bits,a.length=(formulaBits f).length∧assignmentTrue a f=true

theorem native_solve_uniform (f : CNF) :
    ∃ t,∀ T,(formulaBits f).length≤T→
      (iter (step .decision (some nativeCode) (formulaBits f))
        (initial .decision (some nativeCode) T) t).state=
        (if PaddedSAT f then yes else no) := by
  classical
  let a:=List.replicate (formulaBits f).length false
  have hlen:a.length=(formulaBits f).length := by simp [a]
  have hf:FutureSat f a↔PaddedSAT f := by
    unfold FutureSat PaddedSAT
    have hz:bitsValue a=0:=bitsValue_zeros _
    constructor
    · rintro ⟨b,hl,_,h⟩;exact ⟨b,hl.trans hlen,h⟩
    · rintro ⟨b,hl,h⟩;exact ⟨b,hl.trans hlen.symm,by omega,h⟩
  obtain ⟨u,hu⟩:=init_all_uniform (formulaBits f)
  obtain ⟨v,hv⟩:=exhaustive_search_uniform f a (formula_namesFit f a hlen)
  refine ⟨u+v,fun T hT=>?_⟩
  rw [iter_add,hu T hT]
  change (iter (step .decision (some nativeCode) (formulaBits f))
    (cfg T (base 0) 1 0 (tapeWord T a)) v).state=_
  rw [hv T]
  exact if_congr hf rfl rfl

open ATG.PaperII.FairProducer ATG.PaperII.Loader
theorem iter_eq_iterate (f : Config→Config) (c : Config) (t : Nat) :
    iter f c t=iterate f c t := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [iter,iterate,ih]

theorem native_solve_terminal (f : CNF) (v : Bool) (hv:v=true↔PaddedSAT f) :
    PaperI.StandardUDec.NativeFirst nativeCode (formulaBits f) v := by
  classical
  obtain ⟨t,ht⟩:=native_solve_uniform f
  let T:=max t (formulaBits f).length
  let F:=formulaBits f
  let run:=step .decision (some nativeCode) F
  let c:=initial .decision (some nativeCode) T
  have hqcode : nativeCode.q=Q := rfl
  have hterm : (iter run c t).state=(if v then nativeCode.q else nativeCode.q+1) := by
    have h:=ht T (le_max_right _ _)
    rw [hqcode]
    cases v
    · have hn : ¬PaddedSAT f := fun h=>Bool.false_ne_true (hv.mpr h)
      simpa [hn,yes,no,T,F,run,c] using h
    · have hp:PaddedSAT f:=hv.mp rfl
      simpa [hp,yes,no,T,F,run,c] using h
  have htT : t≤T := le_max_left _ _
  have hqt : nativeCode.q≤(iter run c t).state := by rw [hterm];cases v <;> simp
  have hex : ∃ u,nativeCode.q≤(iter run c u).state := ⟨t,hqt⟩
  let j:=Nat.find hex
  have hj : j≤t := Nat.find_min' hex hqt
  have hjterm : nativeCode.q≤(iter run c j).state := Nat.find_spec hex
  have hjlive (n : Nat) (hn:n<j) : (iter run c n).state<nativeCode.q :=
    Nat.lt_of_not_ge (Nat.find_min hex hn)
  have hjpos : 0<j := by
    by_contra hj'
    have he:j=0 := by omega
    have hz:=hjterm
    rw [he,iter] at hz
    change nativeCode.q≤(initial .decision (some nativeCode) T).state at hz
    rw [start_config] at hz
    change nativeCode.q≤0 at hz
    rw [hqcode] at hz
    exact (by decide : ¬Q≤0) hz
  have hfrozen : ∀ n,iter run (iter run c j) n=iter run c j := by
    intro n
    induction n with
    | zero=>simp only [iter]
    | succ n ih=>
      simp only [iter,ih]
      exact terminal_frozen (k:=.decision) (C:=nativeCode) (F:=F) (c:=iter run c j) hjterm
  have hlast : (iter run c j).state=(if v then nativeCode.q else nativeCode.q+1) := by
    have he:iter run c t=iter run c j := by
      rw [show t=j+(t-j) by omega,iter_add,hfrozen]
    rw [←he,hterm]
  let cs:=makeChain run (initial .decision (some nativeCode) j) j
  have hpad (n : Nat) (hn:n≤j) :
      (iter run (initial .decision (some nativeCode) j) n).state=(iter run c n).state := by
    rw [iter_eq_iterate,iter_eq_iterate]
    have hh:=pad_iterate .decision nativeCode F j (T-j) n native_parses hn
    rw [show j+(T-j)=T by omega] at hh
    exact (congrArg Config.state hh).symm
  have hrows : RowsSem .decision (some nativeCode) F j cs :=
    (checkRows_exact _ _ _ _ _).mp ((checkRows_exact _ _ _ _ _).mpr
      ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩)
  have hrow (n : Nat) (hn:n≤j) : (cs.getD n (initial .decision (some nativeCode) j)).state=
      (iter run c n).state := by
    unfold cs
    rw [makeChain_getD_at _ _ _ _ _ hn,←iter_chain,hpad n hn]
  have hfinal : (cs.getD j (initial .decision (some nativeCode) j)).state=
      (if v then nativeCode.q else nativeCode.q+1) := (hrow j le_rfl).trans hlast
  refine ⟨j,cs,⟨hrows,hjpos,?_,?_⟩,hfinal⟩
  · intro n hn
    rw [hrow n hn.le]
    exact hjlive n hn
  · rw [hfinal]
    cases v <;> simp

#print axioms future_now
#print axioms future_next
#print axioms future_none
#print axioms namesFit_length
#print axioms exhaustive_search_uniform
#print axioms formula_namesFit
#print axioms native_solve_uniform
#print axioms iter_eq_iterate
#print axioms native_solve_terminal
end PaperI.NativeSATSolve
