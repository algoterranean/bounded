import PaperIIFormedValidName
/-! The standard truth side of the SAME literal CN sentence, conditional
only on actual correctness of its formed checker names; no native
source hull or LCC assumption is needed for this direction. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.LiteralStandardSeparation
open PaperI.Native ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.LiteralNativeSentence ATG.PaperII.StandardNativeDecision
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVTextbookTheory
open ATG.GrammarVPVTextbookLK2 ATG.GrammarVPVUniversalSourceLK
noncomputable section

theorem std_valid (N : NativeNames) (x : IEnv Std C2) :
    cnSat Std x (validAtom N) ↔ valid (x 1) := by
  rw [validAtom,cn_equal,ev_std,ev_std]
  exact N.valid_exact _

theorem std_positive (x : IEnv Std C2) :
    cnSat Std x positiveAtom ↔ 0<(show Nat from x 0) := by
  rw [positiveAtom,cn_neg,cn_equal,ev_std,ev_std]
  change (show Nat from x 0)≠0 ↔ _
  exact Nat.pos_iff_ne_zero.symm

theorem std_marked (x : IEnv Std C3) :
    cnSat Std x markedAtom ↔ marked (x 0) := by
  rw [markedAtom,cn_neg,cn_equal,ev_std,ev_std]
  change (x 0).val.length≠0 ↔ (x 0).val≠[]
  simp

theorem std_terminal (N : NativeNames) (b : Bool) (x : IEnv Std C6) :
    cnSat Std x (terminalAtom N b) ↔
      typedVerdict (x 5) (x 4) (x 3) (x 2) (x 1) (x 0) b := by
  rw [terminalAtom,cn_equal,ev_std,ev_std]
  exact N.terminal_exact b x

theorem std_verify (N : NativeNames) (x : IEnv Std C7) :
    cnSat Std x (verifyAtom N) ↔ markedVerify (x 4) (x 0) := by
  rw [verifyAtom,cn_equal,ev_std,ev_std]
  simp only [realizeTerm,eval,ATG.GrammarVPVFormedPower.oT,realizeCode,ATG.GrammarVPVSchemes.bconst]
  rw [N.verifier_exact]
  rfl

theorem std_sat (N : NativeNames) (x : IEnv Std C6) :
    cnSat Std x (satAtom N) ↔ ∃ a : Car .str,markedVerify (x 3) a := by
  rw [satAtom,cn_ex]
  apply exists_congr
  intro a
  rw [std_verify]
  rfl

theorem std_marked_sat (F : PaperI.Native.Bits) :
    (∃ a : Car .str, markedVerify (markedStr F) a) ↔ StdSAT F := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨rawOf a,by simpa only [markedVerify,raw_marked] using ha.2.2⟩
  · rintro ⟨a,ha⟩
    refine ⟨markedStr a,?_,?_,?_⟩
    · simp [markedStr,mark]
    · simp [markedStr,mark]
    · rw [raw_marked,raw_marked]
      exact ha

/-- Every standard model solution of the literal sentence gives one
actual standard legal native code and ordinary fixed degree with
complete actual bounded first-terminal decision on every raw word. -/
theorem std_literal_native (N : NativeNames)
    (h:cnSat Std (fun j=>Fin.elim0 j) (literalTotal N)) : NativeClockedSAT := by
  rw [literalTotal,cn_ex] at h
  obtain ⟨E,h⟩:=h
  rw [cn_ex] at h
  obtain ⟨d,h⟩:=h
  rw [cn_and,cn_and,std_valid,std_positive,cn_all] at h
  obtain ⟨hvalid,hpos,hquery⟩:=h
  change valid E at hvalid
  change 0<(show Nat from d) at hpos
  obtain ⟨A,hA⟩:=hvalid
  have hleg:=ATG.PaperII.FairProducer.parsed_legal E.val A hA
  refine ⟨A,d,hleg,hpos,?_⟩
  intro F
  have h:=hquery (markedStr F)
  rw [queryBody,cn_or,cn_neg,std_marked] at h
  rcases h with h | h
  · have hm:marked (markedStr F):=by simp [marked,markedStr,mark]
    exact False.elim (h hm)
  · rw [cn_ex] at h
    obtain ⟨t,h⟩:=h
    rw [cn_ex] at h
    obtain ⟨z,h⟩:=h
    rw [cn_ex] at h
    obtain ⟨w,h⟩:=h
    simp only [verdictBody,cn_or,cn_and,cn_neg,std_terminal,std_sat] at h
    change (typedVerdict E d (markedStr F) t z w true ∧ (∃ a,markedVerify (markedStr F) a)) ∨
      (typedVerdict E d (markedStr F) t z w false ∧ ¬∃ a,markedVerify (markedStr F) a) at h
    rcases h with ⟨h,hs⟩|⟨h,hs⟩
    · obtain ⟨_,A',he,hv⟩:=h
      rw [hA] at he
      cases he
      change NativeVerdict A d (rawOf (markedStr F)) t z.val w.val true at hv
      rw [raw_marked] at hv
      have ht:=first_from_verdict A d F t z.val w.val true hleg hv
      exact ⟨t,true,ht.1,ht.2,⟨fun _=>(std_marked_sat F).mp hs,fun _=>rfl⟩⟩
    · obtain ⟨_,A',he,hv⟩:=h
      rw [hA] at he
      cases he
      change NativeVerdict A d (rawOf (markedStr F)) t z.val w.val false at hv
      rw [raw_marked] at hv
      have ht:=first_from_verdict A d F t z.val w.val false hleg hv
      exact ⟨t,false,ht.1,ht.2,by have hh:¬StdSAT F:=fun h=>hs ((std_marked_sat F).mpr h); simp [hh]⟩

theorem literal_standard_nonproof (N : NativeNames) (hn:¬NativeClockedSAT) :
    ¬Provable LiteralVPV (literalTotal N) := by
  intro hp
  exact hn (std_literal_native N (theorem_sound Std (image_std LiteralVPV literal_source_true) hp))

theorem literal_two_sided (N : NativeNames) (P : Problem)
    (cc : CanonicalClosure P) (mc : MarkerClosed P.U P.g)
    (cl : ATG.PaperII.LiteralVPVSourceHull.CNClosed P.U P.g) (hn:¬NativeClockedSAT) :
    ¬Provable LiteralVPV (literalTotal N) ∧ ¬Provable LiteralVPV (.neg (literalTotal N)) :=
  ⟨literal_standard_nonproof N hn,literal_native_nonproof N P cc mc cl⟩

#print axioms std_valid
#print axioms std_positive
#print axioms std_marked
#print axioms std_terminal
#print axioms std_verify
#print axioms std_sat
#print axioms std_marked_sat
#print axioms std_literal_native
#print axioms literal_standard_nonproof
#print axioms literal_two_sided
end
end ATG.PaperII.LiteralStandardSeparation
