import Prefix3371
import Signed3371
namespace ATG.PaperII.Transport3371
open ATG.PaperII ATG.PaperII.Prefix3323 ATG.PaperII.Prefix3371 Selector
open ATG.PaperII.FixedReply3363 ATG.PaperII.Signed3371
open ATG.PaperII.Loader PaperI.Native ATG.CanonicalStrings ATG.BinaryPVCut

def body (w:Word):Word := (RawParser.stripMarker w).getD []
def zeroIndex(p w:Word)(n:Nat):Nat:=
  (firstFalse (((body w).drop p.length).take (n-p.length))).getD 0

def zeroChild(p w:Word)(n:Nat):Word :=
  p++List.replicate (zeroIndex p w n) true++[false]

/-- The index is computed by the actual witness scan; the exact same
literal payload satisfies the generated zero child. -/
theorem zeroChild_exact(f:CNF)(p w:Word)(n:Nat)
    (hn:p.length≤n)(hw:n≤formulaWidth f)
    (hV:RawParser.verify (rawQuery (encodeCNF f) p) w=true)
    (hbad:(body w).take n≠p++List.replicate (n-p.length) true):
    zeroIndex p w n<n-p.length ∧
    RawParser.verify (rawQuery (encodeCNF f) (zeroChild p w n)) w=true:=by
  obtain ⟨a,ha,_,_,_⟩:=(RawParser.verify_iff _ _).mp hV
  have hh:RawParser.stripMarker w=some a:=(RawParser.stripMarker_iff _ _).mpr ha
  have hab:body w=a:=by simp [body,hh]
  rw [hab] at hbad
  have hV':RawParser.verify (rawQuery (encodeCNF f) p) (a++[true])=true:=by simpa [ha] using hV
  obtain ⟨j,hj,he,hchild⟩:=last_yes_zero_child f p a n hn hw hV' hbad
  have hi:zeroIndex p w n=j:=by simp [zeroIndex,hab,he]
  rw [zeroChild,hi]
  exact ⟨hj,by simpa [ha] using hchild⟩

/-- Numeric encodings add a physical marker also to the query prefix
and greedy output bits, so trailing zero preimages are not lost. -/
def queryNum(F p:Nat):Nat :=decodeBits (rawQuery F.bits (body p.bits))
def childNum(p w x:Nat):Nat :=
  decodeBits (zeroChild (body p.bits) w.bits (body x.bits).length++[true])

theorem queryNum_exact(F p:Nat):
    (queryNum F p).bits=rawQuery F.bits (body p.bits):=by
  apply decode_canon_bits
  unfold rawQuery
  split
  · simp [Canon,encodeCNF]
  · split <;> simp [Canon,encodeCNF]

theorem childNum_exact(p w x:Nat):
    (childNum p w x).bits=zeroChild (body p.bits) w.bits (body x.bits).length++[true]:=by
  apply decode_canon_bits
  simp [Canon,List.getLast?_append]

theorem childNum_body(p w x:Nat):
    body (childNum p w x).bits=zeroChild (body p.bits) w.bits (body x.bits).length:=by
  rw [childNum_exact]
  unfold body
  rw [(RawParser.stripMarker_iff _ _).mpr rfl]
  rfl

theorem numeric_zeroChild(F p w x:Nat)(f:CNF)(hf:RawParser.parse F.bits=some f)
    (hn:(body p.bits).length≤(body x.bits).length)
    (hw:(body x.bits).length≤formulaWidth f)
    (hV:RawParser.verify (queryNum F p).bits w.bits=true)
    (hbad:(body w.bits).take (body x.bits).length≠
      body p.bits++List.replicate ((body x.bits).length-(body p.bits).length) true):
    RawParser.verify (queryNum F (childNum p w x)).bits w.bits=true:=by
  have hF:=RawParser.parse_sound hf
  rw [queryNum_exact,←hF] at hV
  rw [queryNum_exact,childNum_body,←hF]
  exact (zeroChild_exact f (body p.bits) w.bits (body x.bits).length hn hw hV hbad).2

theorem numeric_zeroChild_noQ(F p w x:Nat)(A:Code)(d:Nat)(f:CNF)
    (hA:Legal .decision A)(hd:0<d)(hf:RawParser.parse F.bits=some f)
    (hn:(body p.bits).length≤(body x.bits).length)
    (hw:(body x.bits).length≤formulaWidth f)
    (hV:RawParser.verify (queryNum F p).bits w.bits=true)
    (hbad:(body w.bits).take (body x.bits).length≠
      body p.bits++List.replicate ((body x.bits).length-(body p.bits).length) true)
    (hno:positiveNum A d (queryNum F (childNum p w x))=0):
    ∀z,qNum A d (queryNum F (childNum p w x)) w z=0:=
  numeric_missed_positive A d _ w hA hd
    (numeric_zeroChild F p w x f hf hn hw hV hbad) hno

#print axioms zeroChild_exact
#print axioms queryNum_exact
#print axioms childNum_exact
#print axioms childNum_body
#print axioms numeric_zeroChild
#print axioms numeric_zeroChild_noQ
end ATG.PaperII.Transport3371
