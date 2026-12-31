import PaidFiberModel3598
namespace G3510
open G3446 G3478 G3494 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open G3470 PaperI.ActualDecisionSyntax
open ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVConcreteBridge ATG.TwoSorted ATG.StandardV0
noncomputable section
set_option maxHeartbeats 4000000

-- Under an existing canonical baseline the ONLY remaining challenge is an
-- actual satisfying witness against its deterministic NO sign.
theorem canonical_check3606 (E D F Z a w:Nat)
    (h:canonBaseline3574 E D F Z a):
    reducedGameActual E D ⟨F,w⟩ Z a↔
      (F=0∨a≠0∨¬actualVal stdCanonical (stdStr F) (stdStr w)):=by
  let l:=leadActual E D
  let c:Challenge:=⟨F,0⟩
  let c':Challenge:=⟨F,w⟩
  let r:=replyActual l c Z a
  let r':=replyActual l c' Z a
  obtain ⟨hl,hr⟩:=(game_components _ _ _).mp ((reducedGame_exact _ _ _ _ _).mp h.1)
  change reducedGameActual E D c' Z a↔_
  rw [reducedGame_exact]
  have proj (hg:Game l c' r):Game l c' r':=actual_projection l c' r hg
  by_cases hf:F=0
  · refine ⟨fun _=>Or.inl hf,fun _=>proj ((game_components _ _ _).mpr ⟨hl,?_⟩)⟩
    intro hreal
    have hm:MarkedI stdCanonical (stdStr F):=hreal.1
    exact ((marked_nonzero3574 F).mp hm hf).elim
  · have hb:=hr ((real_zero_iff3574 F).mpr hf)
    unfold realReply at hb
    rw [signedMatrix_exact] at hb
    have ht:(actualTerminal l c r true∧actualVal stdCanonical (stdStr F) (stdStr a)∧a≠0) ∨
      (actualTerminal l c r false∧a=0):=canonical_baseline_signed3574 E D F Z a hf h
    rcases ht with hy|hn
    · refine ⟨fun _=>Or.inr (Or.inl hy.2.2),fun _=>proj ((game_components _ _ _).mpr ⟨hl,fun _=>?_⟩)⟩
      unfold realReply
      rw [signedMatrix_exact]
      exact ⟨hb.1,Or.inl ⟨hy.1,hy.2.1⟩⟩
    · constructor
      · intro hg
        right;right
        intro hv
        have hg' : realChallenge c':=by
          refine ⟨(marked_nonzero3574 F).mpr hf,?_⟩
          have hw:=val_width stdCanonical std_satisfies_V0 (stdStr F) (stdStr w) _ hv
          change w.bits.length≤F.bits.length+1 at hw
          simpa only [Nat.size_eq_bits_len] using hw
        have hs:=((game_components _ _ _).mp hg).2 hg'
        unfold realReply at hs
        rw [signedMatrix_exact] at hs
        rcases hs.2 with hy|hn'
        · exact (Bool.noConfusion (terminal_same_formula l c c' r r' false true rfl hn.1 hy.1).2.1)
        · exact hn'.2 hv
      · intro hs
        refine proj ((game_components _ _ _).mpr ⟨hl,fun _=>?_⟩)
        unfold realReply
        rw [signedMatrix_exact]
        refine ⟨hb.1,Or.inr ⟨hn.1,?_⟩⟩
        rcases hs with h0|ha|hval
        · exact (hf h0).elim
        · exact (ha hn.2).elim
        · exact hval

#print axioms canonical_check3606
end
end G3510
