import ActualReduced3566
import TraceCanonical3566

namespace G3510
open G3494 ATG.TwoSorted ATG.StandardV0 ATG.BinaryPVConcreteBridge
open ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVCut ATG.BinaryPVFormation
open PaperI.Native PaperI.NativeFormula PaperI.TerminalFormula PaperI.StandardClocked
set_option maxHeartbeats 3000000

theorem terminal_same_formula (l:Lead)(c c':Challenge)(r r':Reply)(v v':Bool)
    (hf:c.F=c'.F)(h:actualTerminal l c r v)(h':actualTerminal l c' r' v'):
    r.T.size=r'.T.size∧v=v'∧r.Z=r'.Z:=by
  have h0:actualTerminal l c r' v':=by unfold actualTerminal; rw [hf];exact h'
  obtain ⟨ht,hv,hz⟩:=firstRecord_word_functional
    ((std_firstRecord_eval (stdStr l.E) (stdStr c.F) (stdStr r.Z) r.Q.size r.B.size r.N.size r.T.size v).mp h)
    ((std_firstRecord_eval (stdStr l.E) (stdStr c.F) (stdStr r'.Z) r'.Q.size r'.B.size r'.N.size r'.T.size v').mp h0)
  change r.Z.bits=r'.Z.bits at hz
  exact ⟨ht,hv,by simpa only [decode_bits] using congrArg decodeBits hz⟩

-- A valid first real reply can answer every subsequent challenge on the same
-- raw marked formula whenever *any* legitimate reply exists.  The empty
-- challenge branch is handled separately and must not be memoized as real.
theorem real_reply_reuse (l:Lead)(c c':Challenge)(r r':Reply)
    (hf:c.F=c'.F)(h:realReply l c r)(h':realReply l c' r'):
    realReply l c' r∧r.Z=r'.Z:=by
  unfold realReply at h h' ⊢
  rw [signedMatrix_exact] at h h' ⊢
  rcases h with ⟨hc,⟨hy,ha⟩|⟨hn,hw⟩⟩
  all_goals rcases h' with ⟨hc',⟨hy',ha'⟩|⟨hn',hw'⟩⟩
  · obtain ⟨_,_,hz⟩:=terminal_same_formula l c c' r r' true true hf hy hy'
    exact ⟨⟨hc,Or.inl ⟨by rwa [←hf],by rwa [←hf]⟩⟩,hz⟩
  · exact False.elim (Bool.noConfusion (terminal_same_formula l c c' r r' true false hf hy hn').2.1)
  · exact False.elim (Bool.noConfusion (terminal_same_formula l c c' r r' false true hf hn hy').2.1)
  · obtain ⟨_,_,hz⟩:=terminal_same_formula l c c' r r' false false hf hn hn'
    exact ⟨⟨hc,Or.inr ⟨by rwa [←hf],hw'⟩⟩,hz⟩

def reducedGameActual (E D:Nat)(c:Challenge)(Z a:Nat):Prop:=
  standardEval (sixEnv E D c.F c.w Z a) actualReducedAtom

theorem reducedGame_exact (E D:Nat)(c:Challenge)(Z a:Nat):
    reducedGameActual E D c Z a↔Game (leadActual E D) c (replyActual (leadActual E D) c Z a):=by
  unfold reducedGameActual Game actualReducedAtom
  rw [←standard_open (openSub actualExpandMap flatAtom) _,openSub_exact,actual_expand_standard,standard_open]
  rfl

theorem reduced_reply_cache (E D:Nat)(c c':Challenge)(Z a Z' a':Nat)
    (hf:c.F=c'.F)(hc:realChallenge c)(hc':realChallenge c')
    (h:reducedGameActual E D c Z a)(h':reducedGameActual E D c' Z' a'):
    reducedGameActual E D c' Z a∧Z=Z':=by
  rw [reducedGame_exact] at h h' ⊢
  let l:=leadActual E D
  let r:=replyActual l c Z a
  let r':=replyActual l c' Z' a'
  obtain ⟨hl,hr⟩:=(game_components l c r).mp h
  obtain ⟨_,hr'⟩:=(game_components l c' r').mp h'
  obtain ⟨hvalid,hz⟩:=real_reply_reuse l c c' r r' hf (hr hc) (hr' hc')
  have hnew:Game l c' r:=(game_components _ _ _).mpr ⟨hl,fun _=>hvalid⟩
  have hp:=actual_projection l c' r hnew
  change Game l c' (replyActual l c' Z a) ∧ Z=Z'
  exact ⟨hp,hz⟩

#print axioms terminal_same_formula
#print axioms real_reply_reuse
#print axioms reducedGame_exact
#print axioms reduced_reply_cache
end G3510
