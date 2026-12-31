import Transport3371
namespace ATG.PaperII.Transport3371
open ATG.PaperII ATG.PaperII.Prefix3323 ATG.PaperII.Prefix3371 Selector
open ATG.PaperII.FixedReply3363 ATG.PaperII.Signed3371
open ATG.PaperII.Loader PaperI.Native ATG.CanonicalStrings ATG.BinaryPVCut

def legalWidthNum(F:Nat):Nat :=
  ((RawParser.parse F.bits).map formulaWidth).getD 0
def legalFormulaNum(F:Nat):Bool := (RawParser.parse F.bits).isSome
def zeroIndexNum(p w x:Nat):Nat :=
  zeroIndex (body p.bits) w.bits (body x.bits).length
def queriedChildNum(x i:Nat):Nat :=
  decodeBits ((body x.bits).take i++[false,true])

theorem numeric_zeroIndex_bound(F p w x:Nat)
    (hf:legalFormulaNum F=true)
    (hn:(body p.bits).length≤(body x.bits).length)
    (hw:(body x.bits).length≤legalWidthNum F)
    (hV:RawParser.verify (queryNum F p).bits w.bits=true)
    (hbad:(body w.bits).take (body x.bits).length≠
      body p.bits++List.replicate ((body x.bits).length-(body p.bits).length) true):
    zeroIndexNum p w x < (body x.bits).length-(body p.bits).length:=by
  unfold legalFormulaNum at hf
  cases he:RawParser.parse F.bits with
  | none=>simp [he] at hf
  | some f=>
    have hF:=RawParser.parse_sound he
    rw [queryNum_exact,←hF] at hV
    have hw':(body x.bits).length≤formulaWidth f:=by simpa [legalWidthNum,he] using hw
    exact (zeroChild_exact f (body p.bits) w.bits (body x.bits).length hn hw' hV hbad).1

theorem childNum_aligned(p w x:Nat)
    (hguess:body x.bits=body p.bits++
      List.replicate ((body x.bits).length-(body p.bits).length) true)
    (hi:zeroIndexNum p w x < (body x.bits).length-(body p.bits).length):
    childNum p w x=queriedChildNum x ((body p.bits).length+zeroIndexNum p w x):=by
  let i:=zeroIndexNum p w x
  let k:=(body x.bits).length-(body p.bits).length
  have hi':i≤k:=by omega
  have hp:(body x.bits).take ((body p.bits).length+i)=body p.bits++List.replicate i true:=by
    change (body x.bits).take ((body p.bits).length+i)=_
    rw [hguess,take_append_full]
    simp [List.take_replicate] <;> exact hi'
  unfold childNum queriedChildNum zeroChild
  change decodeBits (body p.bits++List.replicate i true++[false]++[true]) =
    decodeBits ((body x.bits).take ((body p.bits).length+i)++[false,true])
  rw [hp]
  simp [List.append_assoc]

/-- Concrete open numerical bridge: only the true-open hypotheses below,
    with the actual FP legal/width, prefix and Q symbols, are needed.
    The scanned index addresses a query on the original greedy path. -/
theorem numeric_aligned_zero_noQ(F p w x:Nat)(A:Code)(d:Nat)
    (hA:Legal .decision A)(hd:0<d)
    (hf:legalFormulaNum F=true)
    (hn:(body p.bits).length≤(body x.bits).length)
    (hw:(body x.bits).length≤legalWidthNum F)
    (hV:RawParser.verify (queryNum F p).bits w.bits=true)
    (hguess:body x.bits=body p.bits++
      List.replicate ((body x.bits).length-(body p.bits).length) true)
    (hbad:(body w.bits).take (body x.bits).length≠body x.bits)
    (hno:positiveNum A d (queryNum F (queriedChildNum x ((body p.bits).length+zeroIndexNum p w x)))=0):
    ∀z,qNum A d (queryNum F (queriedChildNum x ((body p.bits).length+zeroIndexNum p w x))) w z=0:=by
  have hbad':(body w.bits).take (body x.bits).length≠
      body p.bits++List.replicate ((body x.bits).length-(body p.bits).length) true:=by
    rw [←hguess]
    exact hbad
  have hi:=numeric_zeroIndex_bound F p w x hf hn hw hV hbad'
  have ha:=childNum_aligned p w x hguess hi
  unfold legalFormulaNum at hf
  cases he:RawParser.parse F.bits with
  | none=>simp [he] at hf
  | some f=>
    have hw':(body x.bits).length≤formulaWidth f:=by simpa [legalWidthNum,he] using hw
    rw [←ha] at hno ⊢
    exact numeric_zeroChild_noQ F p w x A d f hA hd he hn hw' hV hbad' hno

#print axioms numeric_zeroIndex_bound
#print axioms childNum_aligned
#print axioms numeric_aligned_zero_noQ
end ATG.PaperII.Transport3371
