import CanonicalClock3550

namespace G3510
open G3494 ATG.TwoSorted ATG.StandardV0 ATG.BinaryPVConcreteBridge
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.BinaryPVCut
open PaperI.Native PaperI.RankFormula PaperI.NativeFormula PaperI.TerminalFormula
open PaperI.ActualDecisionSyntax PaperI.StandardClocked PaperI.OrdinaryVerifier
open PaperI.TransitionProof
noncomputable section
set_option maxHeartbeats 4000000

-- The entire physical dynamic Z and submitted YES assignment remain actual
-- words. Reconstruct only redundant receipt fields from their paid input.
def recoverReply (l:Lead)(c:Challenge)(Z a:Nat):Reply:=
  match parseMarked .decision l.E.bits,unmark c.F.bits with
  | some C,some raw=>
    match inferTime C.q raw.length Z.size with
    | some t=>⟨lengthCarrier t,lengthCarrier C.q,lengthCarrier (width C.q),
        lengthCarrier raw.length,Z,clockWord (raw.length+2) t l.D.size,a⟩
    | none=>⟨0,0,0,0,Z,0,a⟩
  | _,_=>⟨0,0,0,0,Z,0,a⟩

def recoveredFields (l:Lead)(r:Reply):Reply:=
  ⟨lengthCarrier r.T.size,lengthCarrier r.Q.size,lengthCarrier r.B.size,lengthCarrier r.N.size,
    r.Z,clockWord (r.N.size+2) r.T.size l.D.size,r.a⟩

def actualTerminal (l:Lead)(c:Challenge)(r:Reply)(v:Bool):Prop:=
  Eval stdCanonical (terminalNums stdCanonical r.Q.size r.B.size r.N.size r.T.size)
    (terminalStrings stdCanonical (stdStr l.E) (stdStr c.F) (stdStr r.Z)) (firstRecord v)

theorem recover_fields (l:Lead)(c:Challenge)(r:Reply)(v:Bool)(h:actualTerminal l c r v):
    recoverReply l c r.Z r.a=recoveredFields l r:=by
  obtain ⟨C,raw,hp,hq,hb,hF,hn,hl⟩:=actual_trace_len h
  change parseMarked .decision l.E.bits=some C at hp
  change c.F.bits=mark raw at hF
  have hu:unmark c.F.bits=some raw:=by rw [hF];exact unmark_mark raw
  have ht:=actual_trace_infer h
  change inferTime r.Q.size r.N.size r.Z.bits.length=some r.T.size at ht
  rw [Nat.size_eq_bits_len,hq,hn] at ht
  unfold recoverReply
  simp only [hp,hu,ht,recoveredFields,hq,hb,hn]

theorem terminal_positive_time (l:Lead)(c:Challenge)(r:Reply)(v:Bool)(h:actualTerminal l c r v):
    1≤r.T.size:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hfirst,_⟩:=
    firstRecord_sound ((std_firstRecord_eval (stdStr l.E) (stdStr c.F) (stdStr r.Z)
      r.Q.size r.B.size r.N.size r.T.size v).mp h)
  exact hfirst.2.1

theorem recover_realReply (l:Lead)(c:Challenge)(r:Reply)(h:realReply l c r):
    realReply l c (recoverReply l c r.Z r.a):=by
  unfold realReply at h
  have hdec:=(signedMatrix_exact stdCanonical l.D.size r.T.size r.Q.size r.B.size r.N.size
    (stdStr l.E) (stdStr c.F) (stdStr c.w) (stdStr r.Z) (stdStr r.K) (stdStr r.a)
    (fun _=>l.D.size) (fun _=>stdStr l.E)).mp h
  rcases hdec with ⟨hclk,⟨hy,hv⟩|⟨hn,hv⟩⟩
  · rw [recover_fields l c r true hy]
    unfold realReply recoveredFields
    simp only [lengthCarrier_size]
    apply (signedMatrix_exact stdCanonical l.D.size r.T.size r.Q.size r.B.size r.N.size
      (stdStr l.E) (stdStr c.F) (stdStr c.w) (stdStr r.Z)
      (stdStr (clockWord (r.N.size+2) r.T.size l.D.size)) (stdStr r.a)
      (fun _=>l.D.size) (fun _=>stdStr l.E)).mpr
    exact ⟨clock_replace _ _ _ _ (terminal_positive_time l c r true hy) hclk,Or.inl ⟨hy,hv⟩⟩
  · rw [recover_fields l c r false hn]
    unfold realReply recoveredFields
    simp only [lengthCarrier_size]
    apply (signedMatrix_exact stdCanonical l.D.size r.T.size r.Q.size r.B.size r.N.size
      (stdStr l.E) (stdStr c.F) (stdStr c.w) (stdStr r.Z)
      (stdStr (clockWord (r.N.size+2) r.T.size l.D.size)) (stdStr r.a)
      (fun _=>l.D.size) (fun _=>stdStr l.E)).mpr
    exact ⟨clock_replace _ _ _ _ (terminal_positive_time l c r false hn) hclk,Or.inr ⟨hn,hv⟩⟩

-- Standard projection/reconstruction equivalence uses the original matrix
-- including false-guard cases and the original legal-code fields.
def ReducedGame (l:Lead)(c:Challenge)(Z a:Nat):Prop:=Game l c (recoverReply l c Z a)

theorem projectGame (l:Lead)(c:Challenge)(r:Reply)(h:Game l c r):
    ReducedGame l c r.Z r.a:=by
  obtain ⟨hl,hr⟩:=(game_components l c r).mp h
  exact (game_components l c _).mpr ⟨hl,fun hc=>recover_realReply l c r (hr hc)⟩

theorem liftGame (l:Lead)(c:Challenge)(Z a:Nat)(h:ReducedGame l c Z a):
    Game l c (recoverReply l c Z a):=h

theorem receipt_projection (l:Lead)(c:Challenge):
    (∃r:Reply,Game l c r)↔∃Z a:Nat,ReducedGame l c Z a:=by
  constructor
  · rintro ⟨r,h⟩;exact ⟨r.Z,r.a,projectGame l c r h⟩
  · rintro ⟨Z,a,h⟩;exact ⟨recoverReply l c Z a,h⟩

-- Both static leading fields and redundant physical receipt fields
-- can now be removed from the STANDARD finite-game interface.
def TwoFieldGame (E D:Nat)(c:Challenge)(Z a:Nat):Prop:=
  ReducedGame (canonicalLead E D) c Z a

theorem reduced_ordinary_game:
    (∃l:Lead,∀c:Challenge,∃r:Reply,Game l c r)↔
    ∃E D:Nat,∀c:Challenge,∃Z a:Nat,TwoFieldGame E D c Z a:=by
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨r,hr⟩:=h ⟨0,0⟩
    have hl:legalLead l:=((game_components l _ r).mp hr).1
    refine ⟨l.E,l.D,?_⟩
    intro c
    obtain ⟨r',hr'⟩:=h c
    exact ⟨r'.Z,r'.a,projectGame _ c r' ((canonicalLead_game l hl c r').mp hr')⟩
  · rintro ⟨E,D,h⟩
    refine ⟨canonicalLead E D,?_⟩
    intro c
    obtain ⟨Z,a,hr⟩:=h c
    exact ⟨recoverReply (canonicalLead E D) c Z a,hr⟩

theorem std_twoField_ordinary:
    ATG.BinaryPVFOL.Holds ATG.BinaryPVFOL.standardStructure Fin.elim0 ATG.PaperII.BinarySharpSAT1071.BinaryTDec↔
    ∃E D:Nat,∀c:Challenge,∃Z a:Nat,TwoFieldGame E D c Z a:=
  std_ordinary_game.trans reduced_ordinary_game

#print axioms recover_fields
#print axioms terminal_positive_time
#print axioms recover_realReply
#print axioms projectGame
#print axioms receipt_projection
#print axioms reduced_ordinary_game
#print axioms std_twoField_ordinary
end
end G3510
