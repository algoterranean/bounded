import BaselineCanonical3574
namespace G3510
open G3494 G3478 ATG.TwoSorted ATG.StandardV0 ATG.BinaryPVConcreteBridge
noncomputable section
set_option maxHeartbeats 3500000

theorem yes_baseline_val3574 (E D F Z a a':Nat)(hf:F≠0)
    (hy:actualTerminal (leadActual E D) ⟨F,0⟩
        (replyActual (leadActual E D) ⟨F,0⟩ Z a) true)
    (h':baseline3574 E D F Z a'):
    actualVal stdCanonical (stdStr F) (stdStr a'):=by
  let l:=leadActual E D
  let c:Challenge:=⟨F,0⟩
  let r:=replyActual l c Z a
  let r':=replyActual l c Z a'
  have hgame:Game l c r':=(reducedGame_exact _ _ _ _ _).mp h'
  have hreal:=((game_components _ _ _).mp hgame).2 ((real_zero_iff3574 F).mpr hf)
  unfold realReply at hreal
  rw [signedMatrix_exact] at hreal
  rcases hreal with ⟨_,⟨_,hv⟩|⟨hn,_⟩⟩
  · exact hv
  · exact False.elim (Bool.noConfusion (terminal_same_formula l c c r r' true false rfl hy hn).2.1)

-- For a fixed nonzero F whose genuine canonical baseline has YES,
-- the complete physical canonical-reply fiber is exactly the satisfying
-- assignment fiber.  No extra history information can vary.
theorem canonical_yes_fiber3574 (E D F Z a Z' a':Nat)(hf:F≠0)
    (h:canonBaseline3574 E D F Z a)
    (hy:actualTerminal (leadActual E D) ⟨F,0⟩
        (replyActual (leadActual E D) ⟨F,0⟩ Z a) true):
    canonBaseline3574 E D F Z' a'↔Z'=Z∧actualVal stdCanonical (stdStr F) (stdStr a'):=by
  constructor
  · intro hh
    have hz:=canon_z_unique3574 E D F Z' a' Z a hh h
    subst Z'
    exact ⟨rfl,yes_baseline_val3574 E D F Z a a' hf hy hh.1⟩
  · rintro ⟨hz,hv⟩
    subst Z'
    let l:=leadActual E D
    let c:Challenge:=⟨F,0⟩
    let r:=replyActual l c Z a
    let r':Reply:={r with a:=a'}
    have hg:Game l c r:=(reducedGame_exact _ _ _ _ _).mp h.1
    obtain ⟨hl,hr⟩:=(game_components _ _ _).mp hg
    have hs:=hr ((real_zero_iff3574 F).mpr hf)
    unfold realReply at hs
    rw [signedMatrix_exact] at hs
    have hs':realReply l c r':=by
      unfold realReply
      rw [signedMatrix_exact]
      exact ⟨hs.1,Or.inl ⟨hy,hv⟩⟩
    have hg':Game l c r':=(game_components _ _ _).mpr ⟨hl,fun _=>hs'⟩
    have hnew:baseline3574 E D F Z a':=(reducedGame_exact _ _ _ _ _).mpr (actual_projection _ _ _ hg')
    exact ⟨hnew,fun hh=>((zero_no_val3574 F) (yes_baseline_val3574 E D F Z a 0 hf hy hh)).elim,
      fun hh=>(hf hh).elim⟩

theorem canonical_no_fiber3574 (E D F Z a Z' a':Nat)(hf:F≠0)
    (h:canonBaseline3574 E D F Z a)
    (hn:actualTerminal (leadActual E D) ⟨F,0⟩
        (replyActual (leadActual E D) ⟨F,0⟩ Z a) false):
    canonBaseline3574 E D F Z' a'↔Z'=Z∧a'=0:=by
  constructor
  · intro hh
    have hz:=canon_z_unique3574 E D F Z' a' Z a hh h
    rcases canonical_baseline_signed3574 E D F Z' a' hf hh with hy|hn'
    · exact False.elim (Bool.noConfusion
        (terminal_same_formula (leadActual E D) ⟨F,0⟩ ⟨F,0⟩
          (replyActual (leadActual E D) ⟨F,0⟩ Z a)
          (replyActual (leadActual E D) ⟨F,0⟩ Z' a') false true rfl hn hy.1).2.1)
    · exact ⟨hz,hn'.2⟩
  · rintro ⟨hz,ha'⟩
    subst Z';subst a'
    rcases canonical_baseline_signed3574 E D F Z a hf h with hy|hn'
    · exact False.elim (Bool.noConfusion
        (terminal_same_formula (leadActual E D) ⟨F,0⟩ ⟨F,0⟩
          (replyActual (leadActual E D) ⟨F,0⟩ Z a)
          (replyActual (leadActual E D) ⟨F,0⟩ Z a) false true rfl hn hy.1).2.1)
    · rwa [←hn'.2]

#print axioms yes_baseline_val3574
#print axioms canonical_yes_fiber3574
#print axioms canonical_no_fiber3574
end
end G3510
