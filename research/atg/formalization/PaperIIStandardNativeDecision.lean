import PaperIIActualTotalSentence
/-! Standard model truth side: exact equivalence of the literal sentence
with a fixed ordinary degree on a genuine native bounded simulation.
No equivalence of arbitrary FP/P languages is assumed in this theorem. -/
namespace ATG.PaperII.StandardNativeDecision
open PaperI.Native ATG.PaperII ATG.PaperII.Loader ATG.PaperII.FairProducer
open ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull ATG.PaperII.FirstOrderHull
open ATG.PaperII.ActualTotalModel ATG.PaperII.ActualTotalSentence
open ATG.PaperII.CanonicalRecords ATG.PaperII.CanonicalBounded ATG.PaperII.DynamicLCC
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped FirstOrder
noncomputable section
abbrev Bits := PaperI.Native.Bits

def StdSAT (F : Bits) : Prop := ∃ a : Bits,rawV F a=true

def boundedFirst (A : Code) (d : Nat) (F : Bits) : Option Nat :=
  let B:=(F.length+2)^d
  firstTerminal (step .decision (some A) F) A.q (initial .decision (some A) B) B

def lastState (A : Code) (F : Bits) (t : Nat) :=
  ((records A F t).getD t (initial .decision (some A) t)).state

/-- Standard fixed-degree ordinary native decision, expressed by the
bounded evaluator rather than existence of supplied proof records. -/
def NativeClockedSAT : Prop :=
  ∃ (A : Code) (d : Nat), Legal .decision A ∧ 0<d ∧
    ∀ F : Bits,∃ (t : Nat) (b : Bool),boundedFirst A d F=some t ∧
      lastState A F t=(if b then A.q else A.q+1) ∧ (b=true↔StdSAT F)

theorem first_from_verdict (A : Code) (d : Nat) (F : Bits) (t : Nat) (z w : Bits) (b : Bool)
    (hA:Legal .decision A) (h:NativeVerdict A d F t z w b) :
    boundedFirst A d F=some t ∧ lastState A F t=(if b then A.q else A.q+1) := by
  obtain ⟨⟨W,hT⟩,_,_,hv⟩:=h
  have hcap:=((term_clock_exact A F d t _).mp ⟨W,hT⟩).2.2
  have ht:=boundedTime_exact A F ((F.length+2)^d) d t _ W hA hT hcap
  have htpos:=hT.2.1.2.1
  change (boundedFirst A d F).getD 0=t at ht
  refine ⟨?_,hv⟩
  cases hh:boundedFirst A d F with
  | none => simp [hh] at ht; omega
  | some s => simp [hh] at ht; rw [ht]

theorem records_first_at_bound (A : Code) (F : Bits) (B t : Nat)
    (hA:Legal .decision A) (ht:t≤B)
    (hl:∀ j<t,(iterate (step .decision (some A) F) (initial .decision (some A) B) j).state<A.q) :
    ∀ j<t,((records A F t).getD j (initial .decision (some A) t)).state<A.q := by
  intro j hj
  have hp:=pad_iterate .decision A F t (B-t) j (serialize_exact _ _ hA) (by omega)
  rw [show t+(B-t)=B by omega] at hp
  have he:=congrArg Config.state hp
  change (iterate (step .decision (some A) F) (initial .decision (some A) B) j).state=
    (iterate (step .decision (some A) F) (initial .decision (some A) t) j).state at he
  unfold records
  rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain,←he]
  exact hl j hj

theorem verdict_from_first (A : Code) (d : Nat) (F : Bits) (t : Nat) (b : Bool)
    (hA:Legal .decision A) (hd:0<d) (h:boundedFirst A d F=some t)
    (hV:lastState A F t=(if b then A.q else A.q+1)) :
    NativeVerdict A d F t (traceWord A F t) (clockWord (F.length+2) t d) b := by
  unfold boundedFirst at h
  obtain ⟨ht,hstop,hlive⟩:=(firstTerminal_exact _ _ _ _ _).mp h
  have htpos:0<t:=by
    by_contra hh
    have he:t=0:=by omega
    subst t
    change A.q≤(initial .decision (some A) ((F.length+2)^d)).state at hstop
    rw [legal_initial_live (serialize_exact _ _ hA)] at hstop
    have :=hA.1
    omega
  have hrows:RowsSem .decision (some A) F t (records A F t):=
    (checkRows_exact _ _ _ _ _).mp (records_check _ _ _)
  have hfirst:firstTerminalRows .decision A F t (records A F t):=by
    refine ⟨hrows,htpos,records_first_at_bound _ _ _ _ hA ht hlive,?_⟩
    change lastState A F t=A.q ∨ lastState A F t=A.q+1
    cases b <;> simp_all
  exact ⟨(term_clock_exact A F d t _).mpr ⟨hd,hfirst,ht⟩,
    traceWord_valid _ _ _ hA,clockWord_valid _ _ _ (by omega) (by omega) ht,hV⟩

theorem std_sem_iff_native (S : Signature) : TotalSem (M:=Val) S ↔ NativeClockedSAT := by
  constructor
  · rintro ⟨A,d,hA,hd,h⟩
    cases A with
    | inl n => contradiction
    | inr E =>
      cases d with
      | inr w => contradiction
      | inl d =>
        change ∃ A,parseMarked .decision E=some A at hA
        obtain ⟨A,hA⟩:=hA
        have hl:=parsed_legal E A hA
        change 0<d at hd
        refine ⟨A,d,hl,hd,?_⟩
        intro F
        obtain ⟨t,z,w,hv⟩:=h (Sum.inr F) trivial
        cases t with
        | inr t=>rcases hv with ⟨h,_⟩|⟨h,_⟩ <;> contradiction
        | inl t=>
          cases z with
          | inl z=>rcases hv with ⟨h,_⟩|⟨h,_⟩ <;> contradiction
          | inr z=>
            cases w with
            | inl w=>rcases hv with ⟨h,_⟩|⟨h,_⟩ <;> contradiction
            | inr w=>
              rcases hv with ⟨hv,hs⟩|⟨hv,hs⟩
              · change ∃ A',parseMarked .decision E=some A' ∧ NativeVerdict A' d F t z w true at hv
                obtain ⟨A',he,hv⟩:=hv
                rw [hA] at he
                cases he
                have hS:StdSAT F:=by
                  obtain ⟨a,ha⟩:=hs
                  cases a with
                  | inl a=>contradiction
                  | inr a=>exact ⟨a,ha⟩
                exact ⟨t,true,(first_from_verdict _ _ _ _ _ _ _ hl hv).1,
                  (first_from_verdict _ _ _ _ _ _ _ hl hv).2,⟨fun _=>hS,fun _=>rfl⟩⟩
              · change ∃ A',parseMarked .decision E=some A' ∧ NativeVerdict A' d F t z w false at hv
                obtain ⟨A',he,hv⟩:=hv
                rw [hA] at he
                cases he
                have hN:¬StdSAT F:=by
                  rintro ⟨a,ha⟩
                  exact hs ⟨Sum.inr a,ha⟩
                exact ⟨t,false,(first_from_verdict _ _ _ _ _ _ _ hl hv).1,
                  (first_from_verdict _ _ _ _ _ _ _ hl hv).2,by simp [hN]⟩
  · rintro ⟨A,d,hA,hd,h⟩
    refine ⟨Sum.inr (markedCode .decision A),Sum.inl d,?_,hd,?_⟩
    · exact ⟨A,serialize_exact _ _ hA⟩
    intro F hF
    cases F with
    | inl F=>contradiction
    | inr F=>
      obtain ⟨t,b,ht,hv,hb⟩:=h F
      have hV:=verdict_from_first A d F t b hA hd ht hv
      refine ⟨Sum.inl t,Sum.inr (traceWord A F t),Sum.inr (clockWord (F.length+2) t d),?_⟩
      cases b
      · right
        refine ⟨⟨A,serialize_exact _ _ hA,hV⟩,?_⟩
        rintro ⟨a,ha⟩
        cases a with
        | inl a=>contradiction
        | inr a=>
          have hh:=hb.mpr ⟨a,ha⟩
          contradiction
      · left
        obtain ⟨a,ha⟩:=hb.mp rfl
        exact ⟨⟨A,serialize_exact _ _ hA,hV⟩,Sum.inr a,ha⟩

theorem standard_sentence (S : Signature) : Val ⊨ TotalSentence S ↔ NativeClockedSAT :=
  (sentence_semantics S).trans (std_sem_iff_native S)

/-- Two genuine first-order models of the same true universal theory,
with opposite truth values of the literal native totality sentence.
The standard-side assumption is the native fixed-clock separation,
not automatically identified with ordinary P!=NP. -/
theorem two_actual_models (S : Signature) (P : Problem) (cc : CanonicalClosure P)
    (cl : OpClosed S P.U P.g) (hn : ¬NativeClockedSAT) :
    (Val ⊨ UT S) ∧ (Val ⊨ (TotalSentence S).not) ∧
    (Hull S P.U P.g cl ⊨ UT S) ∧ (Hull S P.U P.g cl ⊨ TotalSentence S) := by
  refine ⟨inferInstance,?_,source_hull_sentence S P cc cl⟩
  change ¬(Val ⊨ TotalSentence S)
  exact fun h=>hn ((standard_sentence S).mp h)

#print axioms first_from_verdict
#print axioms records_first_at_bound
#print axioms verdict_from_first
#print axioms std_sem_iff_native
#print axioms standard_sentence
#print axioms two_actual_models
end
end ATG.PaperII.StandardNativeDecision
