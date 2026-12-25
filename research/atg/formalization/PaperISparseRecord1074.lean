import PaperISparsePair1073
import PaperIInvalidSearchExact
import PaperIHardLowerStandard

/-! Arbitrary supplied genuine trace, including the real invalid-table
rejecting default. Proof of both metadata determination and verdict
uniqueness at the exact specified clock. -/
namespace PaperI.SparseRecord1074
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.LiveProof PaperI.DynamicProof PaperI.InvalidSearchTrace
open PaperI.HardNative (marked_of_length_bit)
open PaperI.SparseCutTrace1073
open ATG.TwoSorted
open ATG.PaperII.FairProducer (iterate iterate_chain)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def record:Formula:=.or (validNativeTraceFormula .search) invalidNativeTraceFormula
def effectiveQ (E:Bits):Nat:=codeQ (traceMachine .search E)
def stateAt (E F:Bits)(T:Nat):Nat:=
  (iterate (step .search (traceMachine .search E) F) (initial .search (traceMachine .search E) T) T).state

theorem metadata (q b n T:Nat)(E Z F:Bits)
    (h:Eval listModel (dynamicEnv q b n T) (traceStrings E Z F) record):
    q=effectiveQ E ∧ b=width q∧∃ f,F=mark f∧f.length=n:=by
  rcases h with h|h
  · obtain ⟨C,R,hp,hq,hpre,hR⟩:=(staticFormula_exact .search q b E Z).mp
      ((static_rebase .search q b n T E Z F).mp h.1)
    have hb:=rank_forces_width hR
    have hh:Eval listModel (dynamicEnv q (width q) n T) (traceStrings E Z F) (dynamicBodyFormula .search):=by rw [←hb];exact h.2
    have hF:=(dynamic_body_local .search q n T E Z F).mp hh
    exact ⟨by rw [effectiveQ,traceMachine_valid hp];exact hq.symm,hb,_,marked_of_length_bit F n hF.1 hF.2.1⟩
  · obtain ⟨hq,hp,R,hpre,hR⟩:=(invalidStatic_sem q b n T E Z F).mp h.1
    have hb:=rank_forces_width hR
    have hh:Eval listModel (dynamicEnv q (width q) n T) (traceStrings E Z F) invalidBody:=by rw [←hb];exact h.2
    have hF:=(invalidBody_sem q n T E Z F).mp hh
    exact ⟨hq.trans (traceMachine_invalid hp).1.symm,hb,_,marked_of_length_bit F n hF.1 hF.2.1⟩

theorem record_exact (E Z f:Bits)(T:Nat):
    Eval listModel (dynamicEnv (effectiveQ E) (width (effectiveQ E)) f.length T)
      (traceStrings E Z (mark f)) record↔checkPackedTrace .search E (mark f) T Z=true:=by
  cases hp:parseMarked .search E with
  | none=>
    have he:effectiveQ E=traceQ E:=(traceMachine_invalid hp).1
    rw [he]
    constructor
    · rintro (h|h)
      · obtain ⟨C,R,hp',_⟩:=(staticFormula_exact _ _ _ _ _).mp ((static_rebase _ _ _ _ _ _ _ _).mp h.1)
        rw [hp] at hp';contradiction
      · exact (invalidNativeTrace_exact hp).mp h
    · intro h
      exact Or.inr ((invalidNativeTrace_exact hp).mpr h)
  | some C=>
    have he:effectiveQ E=C.q:=by rw [effectiveQ,traceMachine_valid hp];rfl
    rw [he]
    constructor
    · rintro (h|h)
      · exact (valid_native_formula_exact hp).mp h
      · have hi:parseMarked .search E=none:=((invalidStatic_sem _ _ _ _ _ _ _).mp h.1).2.1
        rw [hp] at hi;contradiction
    · intro h
      exact Or.inl ((valid_native_formula_exact hp).mpr h)

theorem actual_flag (E Z f:Bits)(T:Nat)(h:checkPackedTrace .search E (mark f) T Z=true)(v:Bool):
    Eval listModel (dynamicEnv (effectiveQ E) (width (effectiveQ E)) f.length T)
      (traceStrings E Z (mark f)) (flag v)↔
      stateAt E f T=if v then effectiveQ E else effectiveQ E+1:=by
  obtain ⟨R,W,hg,he,hw⟩:=(checkPacked_exact (unmark_mark f)).mp h
  obtain ⟨hr,cs,hd,hs⟩:=(wireTrace_exact (unmark_mark f)).mp hw
  let M:=traceMachine .search E
  let q:=effectiveQ E
  change (packedCodec .search q f.length T).good (R,W) at hg
  change decodeList (decodeWire .search q f.length T) W=some cs at hd
  have hn:W.length=T+1:=by
    have hh:=decodeList_length hd
    have hh':=hs.1
    omega
  have hdec:=decodeList_nth hd dummyWire (initial .search M T) (i:=T) (by omega:T<W.length)
  have hcode:=decodeWire_canonical hdec
  have hcs:cs=makeChain (step .search M f) (initial .search M T) T:=
    checkRows_unique ((checkRows_exact _ _ _ _ _).mpr hs)
      ((checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩)
  subst Z
  rw [flag_eval,rowBaseN_exact]
  unfold bitAt
  change (packTrace .search q f.length T R W).getD (rowBase .search q f.length T T+(if v then q else q+1)) false=true↔_
  rw [packed_state_bit hg le_rfl (by cases v <;>simp),hcode]
  change (oneHot (q+2) (cs.getD T (initial .search M T)).state).getD (if v then q else q+1) false=true↔_
  rw [oneHot_get (by cases v <;>simp <;>omega),hcs,←iterate_chain]
  simp [stateAt,M,q,eq_comm]

theorem exact_record_flag (q b n T:Nat)(E Z F:Bits)
    (h:Eval listModel (dynamicEnv q b n T) (traceStrings E Z F) record)(v:Bool):
    Eval listModel (dynamicEnv q b n T) (traceStrings E Z F) (flag v)↔
      stateAt E (F.take n) T=if v then q else q+1:=by
  obtain ⟨hq,hb,f,hF,hn⟩:=metadata q b n T E Z F h
  subst q;subst b;subst n;subst F
  have htake:(mark f).take f.length=f:=by simp [mark,List.take_append_of_le_length]
  rw [htake]
  exact actual_flag E Z f T ((record_exact E Z f T).mp h) v

theorem record_exists (E f:Bits)(T:Nat):
    ∃ Z,Eval listModel (dynamicEnv (effectiveQ E) (width (effectiveQ E)) f.length T)
      (traceStrings E Z (mark f)) record∧ATG.CanonicalStrings.Canon Z:=by
  cases hp:parseMarked .search E with
  | none=>
    obtain ⟨Z,hZ⟩:=invalidNativeTrace_exists (F:=f) hp T
    have he:effectiveQ E=traceQ E:=(traceMachine_invalid hp).1
    rw [he]
    exact ⟨Z,Or.inr hZ,PaperI.HardNative.invalidNativeTrace_canonical _ _ _ _ _ _ hZ⟩
  | some C=>
    have he:effectiveQ E=C.q:=by rw [effectiveQ,traceMachine_valid hp];rfl
    rw [he]
    exact ⟨PaperI.SparseHorizon1073.history C f T,
      Or.inl ((valid_native_formula_exact hp).mpr (PaperI.SparseHorizon1073.history_check C E f T hp)),
      PaperI.SparseHorizon1073.history_canon C f T⟩

#print axioms metadata
#print axioms record_exact
#print axioms actual_flag
#print axioms exact_record_flag
#print axioms record_exists
end
end PaperI.SparseRecord1074
