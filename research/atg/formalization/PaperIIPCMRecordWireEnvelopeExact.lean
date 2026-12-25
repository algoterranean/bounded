import PaperIIPCMRecordWireEnvelope
import PaperIIPCMRecordWireShape
import PaperIIPCMRecordWireInverse
import PaperIIPCMRecordFrozen
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordWireEnvelopeExact
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordOutputShape
open PCMRecordEnvelope PCMRecordMeasuredRule PCMRecordCanonical PCMRecordTransition PCMRecordTapeCells
open PCMRecordWireShape PCMRecordWireInverse PCMRecordWireEnvelope PCMRecordFrozen ConePack

/-- Exact actual native envelope input: original raw F, literal rank
table, encoded code table, two physical wire records (original order),
and an actual unary horizon. -/
def stepWireInput (F:Word) (R table:List Word) (before after:WireRow) (T:Nat):Word:=
  encode [F,encode R,encode table,wireRecord before,wireRecord after,List.replicate T true]

theorem canonical_wire_state (k:Kind) (q n T:Nat) (c:Config):
    nth 0 (wireRecord (encodeWire k q n T c))=oneHot (q+2) c.state := by rw [wire_state];rfl

theorem canonical_wire_input (k:Kind) (q n T:Nat) (c:Config):
    nth 1 (wireRecord (encodeWire k q n T c))=oneHot (n+2) c.inputHead := by rw [wire_input];rfl

theorem canonical_heads_len (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c):
    (encodeWire k q n T c).workHeads.length=tapes k := by simp [encodeWire,hc.headsLen]

theorem canonical_cells_len (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c):
    (encodeWire k q n T c).workCells.length=tapes k := by simp [encodeWire,hc.cellsLen]

theorem canonical_wire_head (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c) (j:Nat) (hj:j<tapes k):
    nth (2+j) (wireRecord (encodeWire k q n T c))=oneHot (T+1) (c.workHeads.getD j 0) := by
  rw [wire_head _ _ _ hj (canonical_heads_len _ _ _ _ _ hc)]
  have hj':j<c.workHeads.length:=by rw [hc.headsLen];exact hj
  simp [encodeWire,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj']

theorem canonical_wire_cells (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c) (j:Nat) (hj:j<tapes k):
    nth (2+tapes k+j) (wireRecord (encodeWire k q n T c))=flatTrit (c.workCells.getD j []) := by
  rw [wire_cells _ _ _ hj (canonical_heads_len _ _ _ _ _ hc) (canonical_cells_len _ _ _ _ _ hc)]
  have hj':j<c.workCells.length:=by rw [hc.cellsLen];exact hj
  simp [encodeWire,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj',flatTrit,List.flatMap]

theorem canonical_wire_outLength (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c):
    nth (2+2*tapes k) (wireRecord (encodeWire k q n T c))=
      if k=.search then oneHot (T+1) c.output.length else [] := by
  rw [wire_outLength _ _ (canonical_heads_len _ _ _ _ _ hc) (canonical_cells_len _ _ _ _ _ hc)]
  rfl

theorem canonical_wire_outBits (k:Kind) (q n T:Nat) (c:Config) (hc:LocalShape k q n T c):
    nth (3+2*tapes k) (wireRecord (encodeWire k q n T c))=
      if k=.search then c.output++List.replicate (T+1-c.output.length) false else [] := by
  rw [wire_outBits _ _ (canonical_heads_len _ _ _ _ _ hc) (canonical_cells_len _ _ _ _ _ hc)]
  rfl

theorem measureFunction_exact (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c:Config)
    (hc:LocalShape k q F.length T c) (w:Word) (a j:Nat) (hj:j<4+2*tapes k)
    (hf:nth 0 w=F) (ht:nth 2 w=encode table) (hw:nth a w=wireRecord (encodeWire k q F.length T c)):
    measureFunction k a j w=measurementField q T F c table j := by
  match j with
  | 0=>exact hf
  | 1=>change nth 0 (nth a w)=_;rw [hw,canonical_wire_state];rfl
  | 2=>change nth 1 (nth a w)=_;rw [hw,canonical_wire_input];rfl
  | 3=>exact ht
  | j+4=>
    have hi:j/2<tapes k:=by omega
    by_cases hm:j%2=0
    · simp only [measureFunction,measurementField,if_pos hm,atWire]
      rw [hw,canonical_wire_head _ _ _ _ _ hc _ hi]
    · simp only [measureFunction,measurementField,if_neg hm,atWire]
      rw [hw,canonical_wire_cells _ _ _ _ _ hc _ hi]

theorem measureWire_exact (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c:Config)
    (hc:LocalShape k q F.length T c) (w:Word) (a:Nat)
    (hf:nth 0 w=F) (ht:nth 2 w=encode table) (hw:nth a w=wireRecord (encodeWire k q F.length T c)):
    measureWire k a w=measurementRecord k q T F c table := by
  unfold measureWire packFields measurementRecord
  apply congrArg encode
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_ofFn,List.getElem_ofFn]
    exact measureFunction_exact _ _ _ _ _ _ hc _ _ _ (by simpa using hi) hf ht hw

theorem payload_exact (k:Kind) (q T:Nat) (F:Word) (c:Config) (hc:LocalShape k q F.length T c)
    (w:Word) (a:Nat) (hw:nth a w=wireRecord (encodeWire k q F.length T c))
    (hT:nth 5 w=List.replicate T true) (hO:c.output.length<T+1)
    (hD:k=.decision→c.output=[]):
    payload k a w=c.output := by
  cases k
  · change outPayload (outInput .search a w)=_
    have hU:outInput .search a w=pairRaw (List.replicate (T+1) true)
      (encode [oneHot (T+1) c.output.length,c.output++List.replicate (T+1-c.output.length) false]) := by
      unfold outInput outPairRecord packFields
      simp only [List.map_cons,List.map_nil,atWire]
      rw [hT,hw,canonical_wire_outLength _ _ _ _ _ hc,canonical_wire_outBits _ _ _ _ _ hc]
      simp only [if_pos rfl,if_true]
      change pairRaw (List.replicate T true++List.replicate 1 true) _=_
      rw [←List.replicate_add]
    rw [hU,output_payload_exact _ _ _ c.output.length]
    · simp
    · rw [List.length_replicate]
      exact decodeHot_exact.mpr ⟨hO,rfl⟩
    · simp;omega
  · exact (hD rfl).symm

theorem wireEnvelope_exact (k:Kind) (q T:Nat) (F:Word) (R table:List Word) (c d:Config)
    (hc:LocalShape k q F.length T c) (hd:LocalShape k q F.length T d)
    (hO:c.output.length<T+1) (hP:d.output.length<T+1)
    (hD:k=.decision→c.output=[]) (hE:k=.decision→d.output=[])
    (hR:R=rankRows q):
    wireEnvelope k (stepWireInput F R table (encodeWire k q F.length T c) (encodeWire k q F.length T d) T)=
      envelope k q T F table c d := by
  let x:=stepWireInput F R table (encodeWire k q F.length T c) (encodeWire k q F.length T d) T
  have hf:nth 0 x=F:=nth_encode _ _ (by simp)
  have ht:nth 2 x=encode table:=nth_encode _ _ (by simp)
  have hb:nth 3 x=wireRecord (encodeWire k q F.length T c):=nth_encode _ _ (by simp)
  have ha:nth 4 x=wireRecord (encodeWire k q F.length T d):=nth_encode _ _ (by simp)
  have hT:nth 5 x=List.replicate T true:=nth_encode _ _ (by simp)
  have hr:nth 1 x=encode R:=nth_encode _ _ (by simp)
  change packFields _ x=_
  simp only [packFields,List.map_cons,List.map_nil]
  rw [measureWire_exact _ _ _ _ _ _ hc _ _ hf ht hb,measureWire_exact _ _ _ _ _ _ hd _ _ hf ht ha,
    payload_exact _ _ _ _ _ hc _ _ hb hT hO hD,payload_exact _ _ _ _ _ hd _ _ ha hT hP hE,hr,hR]
  rfl

/-- Actual wire record converter plus native step machine, exactly
original Native.step on any successfully decoded supplied literal
before/after rows of an actual legal parsed machine. -/
theorem wireStepCheck_exact (k:Kind) (T:Nat) (E F:Word) (C:Code) (c d:Config) (b a:WireRow)
    (hp:parseMarked k E=some C) (hb:decodeWire k C.q F.length T b=some c)
    (ha:decodeWire k C.q F.length T a=some d):
    wireStepCheck k (stepWireInput F (rankRows C.q) (C.rows.map (codeRecord C.q)) b a T)=true ↔
      d=step k (some C) F c := by
  obtain ⟨he,hc,hO,hD⟩:=decodeWire_inverse _ _ _ _ _ _ hb
  obtain ⟨he',hd,hP,hE⟩:=decodeWire_inverse _ _ _ _ _ _ ha
  rw [he,he',wireStepCheck,wireEnvelope_exact _ _ _ _ _ _ _ _ hc hd hO hP hD hE rfl]
  exact stepEnvelope_exact _ _ _ _ _ _ _ hp hc hd

theorem wireStepCheck_terminal (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config) (b a:WireRow)
    (hb:decodeWire k q F.length T b=some c) (ha:decodeWire k q F.length T a=some d)
    (hs:q≤c.state):
    wireStepCheck k (stepWireInput F (rankRows q) table b a T)=true ↔ d=c := by
  obtain ⟨he,hc,hO,hD⟩:=decodeWire_inverse _ _ _ _ _ _ hb
  obtain ⟨he',hd,hP,hE⟩:=decodeWire_inverse _ _ _ _ _ _ ha
  rw [he,he',wireStepCheck,wireEnvelope_exact _ _ _ _ _ _ _ _ hc hd hO hP hD hE rfl]
  exact stepEnvelope_terminal _ _ _ _ _ _ _ hc hd hs

end ATG.PaperII.PCMRecordWireEnvelopeExact

#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.canonical_wire_state
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.canonical_wire_input
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.canonical_heads_len
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.canonical_cells_len
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.canonical_wire_head
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.canonical_wire_cells
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.canonical_wire_outLength
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.canonical_wire_outBits
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.measureFunction_exact
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.measureWire_exact
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.payload_exact
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.wireEnvelope_exact
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.wireStepCheck_exact
#print axioms ATG.PaperII.PCMRecordWireEnvelopeExact.wireStepCheck_terminal
