import PaidTraceNative3582
namespace G3510
open G3494 G3478 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVConcreteBridge
open ATG.TwoSorted ATG.StandardV0
open PaperI.Native PaperI.TerminalFormula PaperI.StandardClocked
open ATG.PaperII.CanonicalRecords (traceWord)
noncomputable section
set_option maxHeartbeats 4000000

-- An actual formed canonical carrier of exactly the same physical
-- length.  At zero it is zero, otherwise one most-significant bit.
def oneCarrier3582 {n:Nat}(t:Term n):Term n:=ms (sh t one) one

theorem oneCarrier_exact3582 {n:Nat}(t:Term n)(x:Args n):
    evalTerm (oneCarrier3582 t) x=lengthCarrier (evalTerm t x).size:=by
  unfold oneCarrier3582 ms sh
  change msp (smash (evalTerm t x) 1) 1=_
  unfold msp smash
  rw [Nat.size_one,Nat.mul_one]
  cases h:(evalTerm t x).size with
  | zero=>rfl
  | succ k=>
    change 2^(k+1)/2^1=2^k
    rw [Nat.pow_succ,show 2^1=2 by decide]
    exact Nat.mul_div_cancel _ (by decide)

theorem oneCarrier_size3582 {n:Nat}(t:Term n)(x:Args n):
    (evalTerm (oneCarrier3582 t) x).size=(evalTerm t x).size:=by
  rw [oneCarrier_exact3582,lengthCarrier_size]

def horizonTerm3582 : Term 6:=oneCarrier3582 TT6
def horizon3574 (E D F Z a:Nat):Nat:=
  evalTerm horizonTerm3582 (sixEnv E D F (0:Nat) Z a)

theorem horizon_eq3582 (E D F Z a:Nat):
    horizon3574 E D F Z a=lengthCarrier (replyActual (leadActual E D) ⟨F,0⟩ Z a).T.size:=by
  unfold horizon3574 horizonTerm3582
  rw [oneCarrier_exact3582]
  rfl

theorem horizon_empty3582 (E D F a:Nat):
    horizon3574 E D F 0 a=0:=by
  unfold horizon3574 horizonTerm3582
  rw [oneCarrier_exact3582,TT6,shortCarrier_exact]
  change lengthCarrier (min _ (0:Nat).size)=0
  rw [Nat.size_zero,Nat.min_zero]
  rfl

-- Explicit verified producer interface.  If the old WRep-to-formed
-- compiler is reloaded, this is directly instantiated by its actual
-- checked theorem, not an invented compressed-access function.
structure PaidTraceRep3582 where
  emit : Term 3
  empty : ∀E T:Nat,evalTerm emit ![E,0,T]=0
  physical : ∀E F T:Nat,∀C:PaperI.Native.Code,∀raw:Bits,
    parseMarked .decision E.bits=some C→F.bits=mark raw→
    (evalTerm emit ![E,F,T]).bits=traceWord C raw T.size

theorem paid_recover_standard3582 (dec:PaidTraceRep3582)(E D F Z a:Nat)
    (h:canonBaseline3574 E D F Z a):
    evalTerm dec.emit ![E,F,horizon3574 E D F Z a]=Z:=by
  by_cases hf:F=0
  · subst F
    have hz:Z=0:=(h.2.2 rfl).1
    rw [dec.empty,hz]
  · let l:=leadActual E D
    let c:Challenge:=⟨F,0⟩
    let r:=replyActual l c Z a
    have ht:∃v:Bool,actualTerminal l c r v:=by
      rcases canonical_baseline_signed3574 E D F Z a hf h with hy|hn
      · exact ⟨true,hy.1⟩
      · exact ⟨false,hn.1⟩
    obtain ⟨v,hv⟩:=ht
    obtain ⟨C,raw,hp,hF,hZ⟩:=terminal_word_exact3582 _ _ _ _ hv
    change parseMarked .decision E.bits=some C at hp
    change F.bits=mark raw at hF
    change Z.bits=traceWord C raw r.T.size at hZ
    have he:=dec.physical E F (horizon3574 E D F Z a) C raw hp hF
    rw [horizon_eq3582,lengthCarrier_size,←hZ] at he
    rw [horizon_eq3582]
    simpa only [decode_bits] using congrArg decodeBits he

theorem paid_horizon_canonical3582 (E D F Z a:Nat):
    evalTerm (oneCarrier3582 (.var 0:Term 1)) (fun _=>horizon3574 E D F Z a)=horizon3574 E D F Z a:=by
  rw [oneCarrier_exact3582]
  change lengthCarrier (horizon3574 E D F Z a).size=_
  rw [horizon_eq3582,lengthCarrier_size]

theorem paid_horizon_empty3582 (E D F Z a:Nat)(h:canonBaseline3574 E D F Z a)
    (hf:F=0):horizon3574 E D F Z a=0:=by
  rw [(h.2.2 hf).1];exact horizon_empty3582 _ _ _ _

#print axioms oneCarrier_exact3582
#print axioms oneCarrier_size3582
#print axioms horizon_eq3582
#print axioms horizon_empty3582
#print axioms paid_recover_standard3582
#print axioms paid_horizon_canonical3582
#print axioms paid_horizon_empty3582
end
end G3510
