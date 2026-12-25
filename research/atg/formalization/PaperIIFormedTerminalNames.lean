import PaperIIOldBoundedCompiler
import PaperIClockedTerminal
/-! Actual formed YES/NO native terminal predicates. Their literal
bounded formula is the existing checked chronological record plus the
ordinary capped clock; q,b,n are searched only within supplied word
lengths. No execution history is invented. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.FormedTerminalNames
open ATG.PaperII.Loader
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.LiveProof PaperI.TerminalFormula PaperI.TerminalAmbient PaperI.ClockedTerminal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII.SaturatedSourceHull ATG.PaperII.CanonicalRecords
open ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.LiteralNativeSentence ATG.PaperII.OldBoundedCompiler
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler
noncomputable section
abbrev Bits := PaperI.Native.Bits

theorem supplied_clock_exact (q b n t d : Nat) (E F Z W : Bits) (v : Bool) :
    ClockedRecord listModel E F q b n t d Z W v ↔
      Eval listModel (dynamicEnv q b n t) (traceStrings E Z F) (firstRecord v) ∧
      0<d ∧ checkPackedClock (n+2) t d W=true := by
  have hc : Eval listModel (nc q b n t d) (sc E Z F W) (subBound csN csS clockFormula) ↔
      checkPackedClock (n+2) t d W=true := by
    rw [eval_subBound]
    have he : subNEnv listModel (nc q b n t d) (sc E Z F W) csN=clockEnv (n+2) t d := by
      funext j
      by_cases h0:j=0 <;> by_cases h1:j=1 <;> simp [subNEnv,csN,nc,nTuple,clockEnv,evalTerm,listModel,h0,h1]
    have hs : subSEnv listModel (sc E Z F W) csS=(fun _=>W) := by
      funext j
      simp [subSEnv,csS,sc]
    rw [he,hs]
    exact clockFormula_checker _ _ _ _
  unfold ClockedRecord clockedRecord
  simp only [Eval,prefix_scope,hc]
  change (Record listModel E F q b n t Z v ∧ d≠0 ∧ _) ↔ _
  have he : Record listModel E F q b n t Z v ↔
      Eval listModel (dynamicEnv q b n t) (traceStrings E Z F) (firstRecord v) := by
    rfl
  rw [he]
  simp [Nat.pos_iff_ne_zero]

/-- Completeness for the PARTICULAR supplied trace, not merely
existence of some alternative trace record. -/
theorem first_record_supplied (A : Code) (E F Z : Bits) (t : Nat) (v : Bool)
    (hp:parseMarked .decision E=some A)
    (hz:checkPackedTrace .decision E (mark F) t Z=true)
    (hT:firstTerminalRows .decision A F t (records A F t))
    (hv:((records A F t).getD t (initial .decision (some A) t)).state=(if v then A.q else A.q+1)) :
    Eval listModel (dynamicEnv A.q (width A.q) F.length t) (traceStrings E Z (mark F)) (firstRecord v) := by
  have htr:Eval listModel (dynamicEnv A.q (width A.q) F.length t) (traceStrings E Z (mark F))
      (validNativeTraceFormula .decision):=(valid_native_formula_exact hp).mpr hz
  obtain ⟨R,rows,hgood,he,hwire⟩:=(checkPacked_exact (unmark_mark F)).mp hz
  rw [traceMachine_valid hp] at hgood he
  obtain ⟨_,cs,hd,hs⟩:=(wireTrace_exact (unmark_mark F)).mp hwire
  rw [traceMachine_valid hp] at hd hs
  have hcs:cs=records A F t:=checkRows_unique ((checkRows_exact _ _ _ _ _).mpr hs) (records_check _ _ _)
  subst cs
  refine ⟨htr,?_⟩
  rw [he]
  exact (packed_flags_exact hp hgood hd hs v).mpr ⟨hT,hv⟩

theorem packed_same_parse (A : Code) (E E' F Z : Bits) (t : Nat)
    (h:parseMarked .decision E=some A) (h':parseMarked .decision E'=some A) :
    checkPackedTrace .decision E F t Z=checkPackedTrace .decision E' F t Z := by
  unfold checkPackedTrace
  simp only [traceMachine_valid h,traceMachine_valid h']
  cases hu:unmark F with
  | none=>rfl
  | some raw=>
    cases hz:unpackTrace .decision (codeQ (some A)) raw.length t Z with
    | none=>simp [hz]
    | some p=>
      rcases p with ⟨R,rows⟩
      simp only [hz,checkWireTrace,traceMachine_valid h,traceMachine_valid h']

theorem clocked_supplied_exact (q b n t d : Nat) (E F Z W : Bits) (v : Bool) :
    ClockedRecord listModel E F q b n t d Z W v ↔
      ∃ A raw,parseMarked .decision E=some A ∧ q=A.q ∧ b=width A.q ∧
        F=mark raw ∧ n=raw.length ∧ NativeVerdict A d raw t Z W v := by
  rw [supplied_clock_exact]
  constructor
  · rintro ⟨hfirst,hd,hw⟩
    obtain ⟨A,raw,R,rs,cs,hp,hq,hb,hF,hn,hgood,hpack,hdecode,hT,hV⟩:=firstRecord_sound hfirst
    subst q; subst b; subst n; subst F
    have hz:checkPackedTrace .decision E (mark raw) t Z=true:=
      (valid_native_formula_exact hp).mp hfirst.1
    have hcs:cs=records A raw t:=checkRows_unique ((checkRows_exact _ _ _ _ _).mpr hT.1) (records_check _ _ _)
    subst cs
    have ht:1≤t:=hT.2.1
    have hcap:=packedClock_sound (b:=raw.length+2) (τ:=t) (d:=d) (by omega) ht hw
    have hTerm:(∃ W0,Term A raw d t (records A raw t) W0):=
      (term_clock_exact A raw d t _).mpr ⟨hd,hT,hcap⟩
    have hleg:=ATG.PaperII.FairProducer.parsed_legal E A hp
    refine ⟨A,raw,hp,rfl,rfl,rfl,rfl,hTerm,?_,hw,hV⟩
    rw [←packed_same_parse A E (ATG.PaperII.Loader.markedCode .decision A) (mark raw) Z t hp (serialize_exact _ _ hleg)]
    exact hz
  · rintro ⟨A,raw,hp,rfl,rfl,rfl,rfl,⟨W0,hT⟩,hz,hw,hV⟩
    have hleg:=ATG.PaperII.FairProducer.parsed_legal E A hp
    refine ⟨first_record_supplied A E raw Z t v hp ?_ hT.2.1 hV,hT.1,hw⟩
    rw [packed_same_parse A E (ATG.PaperII.Loader.markedCode .decision A) (mark raw) Z t hp (serialize_exact _ _ hleg)]
    exact hz

abbrev D0 := prepend C6
abbrev D1 := prepend D0
abbrev D2 := prepend D1
abbrev D3 := prepend D2

/-- In the innermost context: n,b,q,dummy,W,Z,t,F,d,E. -/
def terminalBinding : Binding D3 where
  num j:=.sizeVar (if j=0 then 2 else if j=1 then 1 else if j=2 then 0 else if j=4 then 8 else 6)
  str j:=if j=0 then 9 else if j=1 then 5 else if j=3 then 4 else 7
  strType j:=by
    unfold D3 D2 D1 D0
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h3:j=3 <;> simp [h0,h1,h3] <;> rfl

def terminalBody (v : Bool) : BFormula D0 :=
  .ex (.add (.sizeVar 6) .one)
    (.ex (.add (.sizeVar 7) .one)
      (.ex (.add (.sizeVar 6) .one) (translate terminalBinding (clockedRecord v))))

def formedTerminal (v : Bool) : Code 6 C6 .num := decision (compile (terminalBody v))

theorem terminal_binding_num (a : Env C6) (q b n : Nat) :
    oldNum terminalBinding (extend n (extend b (extend q (extend 0 a))))=
      nc q b n (a 2) (a 4) := by
  funext j
  by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> by_cases h4:j=4 <;>
    simp [oldNum,terminalBinding,nc,nTuple,h0,h1,h2,h4] <;> rfl

theorem stringVal_at {k : Nat} {ctx : Fin k→Ty} (v : Binding ctx) (a : Env ctx)
    (i : Nat) (j : Fin k) (he:v.str i=j) (ht:ctx j=.str) :
    stringVal v a i=ht ▸ a j := by
  subst j
  rfl

theorem terminal_binding_str (a : Env C6) (q b n : Nat) :
    oldStr terminalBinding (extend n (extend b (extend q (extend 0 a))))=
      sc (a 5).val (a 1).val (a 3).val (a 0).val := by
  funext j
  change (stringVal terminalBinding (extend n (extend b (extend q (extend 0 a)))) j).val=_
  by_cases h0:j=0
  · subst j
    rw [stringVal_at _ _ _ 9 rfl rfl]
    rfl
  · by_cases h1:j=1
    · subst j
      rw [stringVal_at _ _ _ 5 rfl rfl]
      rfl
    · by_cases h3:j=3
      · subst j
        rw [stringVal_at _ _ _ 4 rfl rfl]
        rfl
      · rw [stringVal_at _ _ _ 7 (by simp [terminalBinding,h0,h1,h3]) rfl]
        simp [sc,sTuple,h0,h1,h3]
        rfl

theorem terminal_search_exact (v : Bool) (a : Env C6) :
    (realizeCode (formedTerminal v)).run a=1 ↔
      ∃ q≤(a 5).val.length,∃ b≤(a 5).val.length,∃ n≤(a 3).val.length,
        ClockedRecord listModel (a 5).val (a 3).val q b n (a 2) (a 4) (a 1).val (a 0).val v := by
  rw [formedTerminal,decision_one,compile_correct]
  simp only [terminalBody,bsat,Base.op,badd,bvar,bconst]
  change (∃ q < (a 5).val.length+1,∃ b < (a 5).val.length+1,∃ n < (a 3).val.length+1,
      bsat (extend n (extend b (extend q (extend 0 a)))) (translate terminalBinding (clockedRecord v))) ↔ _
  simp only [Nat.lt_succ_iff,translate_exact,terminal_binding_num,terminal_binding_str,ClockedRecord]

theorem formed_terminal_exact (v : Bool) (a : Env C6) :
    (realizeCode (formedTerminal v)).run a=1 ↔
      typedVerdict (a 5) (a 4) (a 3) (a 2) (a 1) (a 0) v := by
  rw [terminal_search_exact]
  constructor
  · rintro ⟨q,hq,b,hb,n,hn,h⟩
    obtain ⟨A,raw,hp,_,_,hF,_,hv⟩:=(clocked_supplied_exact q b n (a 2) (a 4) (a 5).val (a 3).val (a 1).val (a 0).val v).mp h
    have hm:marked (a 3):=by unfold marked; rw [hF]; simp [mark]
    have he:(a 3)=markedStr raw:=Subtype.ext hF
    exact ⟨hm,A,hp,by rw [he,raw_marked];exact hv⟩
  · rintro ⟨hm,A,hp,hv⟩
    have hF:mark (rawOf (a 3))=(a 3).val:=congrArg Subtype.val (marked_raw (a 3) hm)
    have hq:=parseMarked_length hp
    have hwidth:=Nat.log2_le_self (A.q+1)
    refine ⟨A.q,by omega,width A.q,?_,(rawOf (a 3)).length,?_,?_⟩
    · unfold width
      omega
    · rw [←hF]
      simp [mark]
    · exact (clocked_supplied_exact _ _ _ _ _ _ _ _ _ _).mpr
        ⟨A,rawOf (a 3),hp,rfl,rfl,hF.symm,rfl,hv⟩

#print axioms packed_same_parse
#print axioms stringVal_at
#print axioms supplied_clock_exact
#print axioms first_record_supplied
#print axioms clocked_supplied_exact
#print axioms terminal_binding_num
#print axioms terminal_binding_str
#print axioms terminal_search_exact
#print axioms formed_terminal_exact
end
end ATG.PaperII.FormedTerminalNames
