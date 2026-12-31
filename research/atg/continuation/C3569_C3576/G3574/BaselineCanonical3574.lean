import AnchorReceipt3566
import PaperIHorizonMarked1072
namespace G3510
open G3494 G3478 ATG.BinaryPVFOL ATG.BinaryPVCut ATG.BinaryPVConcreteBridge
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
open PaperI.Native PaperI.NativeFormula PaperI.TerminalFormula PaperI.StandardClocked
open PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.PrefixReverse
open ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 3500000

def baseline3574 (E D F Z a:Nat):Prop:=reducedGameActual E D ⟨F,0⟩ Z a

theorem marked_nonzero3574 (F:Nat):MarkedI stdCanonical (stdStr F)↔F≠0:=by
  rw [std_marked_exact]
  constructor
  · rintro ⟨raw,hraw⟩ rfl
    change (0:Nat).bits=mark raw at hraw
    have hb:(0:Nat).bits=[]:=List.length_eq_zero_iff.mp (by rw [Nat.size_eq_bits_len];exact Nat.size_zero)
    rw [hb] at hraw
    simp [mark] at hraw
  · intro h
    refine ⟨F.bits.dropLast,?_⟩
    change F.bits=mark F.bits.dropLast
    symm
    apply ATG.PaperIHorizonMarked1072.mark_dropLast _ (bits_canon _)
    intro he
    have hd:=decode_bits F
    rw [he] at hd
    exact h hd.symm

theorem real_zero_iff3574 (F:Nat):realChallenge ⟨F,0⟩↔F≠0:=by
  unfold realChallenge
  change MarkedI stdCanonical (stdStr F)∧(0:Nat).size≤F.size+1↔F≠0
  simp only [marked_nonzero3574,Nat.size_zero,Nat.zero_le,and_true]

theorem zero_no_val3574 (F:Nat):¬actualVal stdCanonical (stdStr F) (stdStr 0):=by
  intro h
  let V:=stdStr F
  let A:=stdStr 0
  let s:=rawInputs stdCanonical V A
  let BF:=basic_facts stdCanonical std_satisfies_V0 s
  change Eval stdCanonical (fun _=>stdCanonical.zero) s actualRawVerifierFormula ∨
    Eval stdCanonical (fun _=>stdCanonical.zero) s emptyCase at h
  have hb:(0:Nat).bits=[]:=List.length_eq_zero_iff.mp (by rw [Nat.size_eq_bits_len];exact Nat.size_zero)
  rcases h with h|h
  · obtain ⟨N,hg⟩:=(actualRawVerifierFormula_semI BF std_satisfies_V0 s _).mp h
    change GlobalRawVerifier stdCanonical V A N at hg
    obtain ⟨_,_,_,cap,_,hm,_,_,_⟩:=hg
    change rawBit (suc stdCanonical cap) (0:Nat).bits at hm
    rw [hb] at hm
    simp [rawBit] at hm
  · have hl:=h.2.2.1
    change (0:Nat).bits.length=1 at hl
    rw [hb] at hl
    simp at hl

theorem baseline_empty3574 (E D Z a:Nat)(h:baseline3574 E D 0 Z a):
    baseline3574 E D 0 0 0:=by
  unfold baseline3574 at h ⊢
  rw [reducedGame_exact] at h ⊢
  exact (game_components _ _ _).mpr ⟨((game_components _ _ _).mp h).1,
    fun hc=>((real_zero_iff3574 0).mp hc rfl).elim⟩

theorem baseline_z_unique3574 (E D F Z a Z' a':Nat)(hf:F≠0)
    (h:baseline3574 E D F Z a)(h':baseline3574 E D F Z' a'):Z=Z':=
  (reduced_reply_cache E D ⟨F,0⟩ ⟨F,0⟩ Z a Z' a' rfl
    ((real_zero_iff3574 F).mpr hf) ((real_zero_iff3574 F).mpr hf) h h').2

-- Canonical baseline reply rule: impossible to hide junk in the dummy
-- assignment. The zero-acceptance condition is a genuine reduced check.
def canonBaseline3574 (E D F Z a:Nat):Prop:=
  baseline3574 E D F Z a ∧
  (baseline3574 E D F Z 0→a=0) ∧
  (F=0→Z=0∧a=0)

theorem choose_baseline3574 (E D F Z a:Nat)(h:baseline3574 E D F Z a):
    ∃Z' a',canonBaseline3574 E D F Z' a':=by
  by_cases hf:F=0
  · subst F
    exact ⟨0,0,baseline_empty3574 E D Z a h,fun _=>rfl,fun _=>⟨rfl,rfl⟩⟩
  · by_cases hz:baseline3574 E D F Z 0
    · exact ⟨Z,0,hz,fun _=>rfl,fun hh=>(hf hh).elim⟩
    · exact ⟨Z,a,h,fun hh=>(hz hh).elim,fun hh=>(hf hh).elim⟩

theorem canon_z_unique3574 (E D F Z a Z' a':Nat)
    (h:canonBaseline3574 E D F Z a)(h':canonBaseline3574 E D F Z' a'):Z=Z':=by
  by_cases hf:F=0
  · exact ((h.2.2 hf).1).trans ((h'.2.2 hf).1).symm
  · exact baseline_z_unique3574 E D F Z a Z' a' hf h.1 h'.1

theorem canonical_baseline_signed3574 (E D F Z a:Nat)(hf:F≠0)
    (h:canonBaseline3574 E D F Z a):
    let l:=leadActual E D
    let c:Challenge:=⟨F,0⟩
    let r:=replyActual l c Z a
    (actualTerminal l c r true∧actualVal stdCanonical (stdStr F) (stdStr a)∧a≠0)∨
    (actualTerminal l c r false∧a=0):=by
  let l:=leadActual E D
  let c:Challenge:=⟨F,0⟩
  let r:=replyActual l c Z a
  have hg:Game l c r:=(reducedGame_exact E D c Z a).mp h.1
  obtain ⟨hl,hr⟩:=(game_components _ _ _).mp hg
  have hd:=hr ((real_zero_iff3574 F).mpr hf)
  unfold realReply at hd
  rw [signedMatrix_exact] at hd
  rcases hd with ⟨hclk,⟨hy,hval⟩|⟨hn,hval⟩⟩
  · refine Or.inl ⟨hy,hval,?_⟩
    intro ha
    change actualVal stdCanonical (stdStr F) (stdStr a) at hval
    rw [ha] at hval
    exact zero_no_val3574 F hval
  · let r0:Reply:={r with a:=0}
    have hv:realReply l c r0:=by
      unfold realReply
      rw [signedMatrix_exact]
      exact ⟨hclk,Or.inr ⟨hn,hval⟩⟩
    have hg0:Game l c r0:=(game_components _ _ _).mpr ⟨hl,fun _=>hv⟩
    have hp:=actual_projection l c r0 hg0
    have h0:baseline3574 E D F Z 0:=(reducedGame_exact E D c Z 0).mpr hp
    exact Or.inr ⟨hn,h.2.1 h0⟩

#print axioms marked_nonzero3574
#print axioms real_zero_iff3574
#print axioms zero_no_val3574
#print axioms baseline_empty3574
#print axioms baseline_z_unique3574
#print axioms choose_baseline3574
#print axioms canon_z_unique3574
#print axioms canonical_baseline_signed3574
end
end G3510
