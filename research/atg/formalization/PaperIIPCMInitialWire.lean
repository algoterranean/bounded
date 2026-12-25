import PaperIIPCMWireFieldsExact
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMInitialWire
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordHeadStep
open PCMTraceDims PCMWireFields ConePack

def zeros (f:Word→Word) (w:Word):Word:=List.replicate (f w).length false
theorem zeros_rep (f:Word→Word) (h:WRep f):WRep (zeros f):=
  PCMWordCompFull.wordComp (fun w=>List.replicate w.length false) f ProducerClockFields.zeros_rep h

def hotZero (f:Word→Word) (w:Word):Word:=[true]++List.replicate ((f w).length-1) false
theorem hotZero_rep (f:Word→Word) (hf:WRep f):WRep (hotZero f):=by
  have hp:=PCMWordCompFull.wordComp predWord f predWord_rep hf
  have hz:=zeros_rep (fun w=>predWord (f w)) hp
  have h:=ProducerClockFields.append_rep _ _ (ProducerBasic.const_rep [true]) hz
  have he:(fun w=>[true]++zeros (fun w=>predWord (f w)) w)=hotZero f:=by
    funext w
    simp [hotZero,zeros,predWord_tail,List.length_tail]
  rwa [he] at h

theorem hotZero_exact (f:Word→Word) (w:Word) (hp:0<(f w).length):
    hotZero f w=oneHot (f w).length 0:=by
  unfold hotZero
  rw [show (f w).length=(f w).length-1+1 by omega]
  have H:oneHot ((f w).length-1+1) 0=ClockRecord.oneHot ((f w).length-1) 0:=rfl
  rw [H,ProducerClockFields.oneHot_split _ _ (by omega)]
  simp

def outputHot (k:Kind):Word→Word:=if k=.search then hotZero tPlus else fun _=>[]
def outputZeros (k:Kind):Word→Word:=if k=.search then zeros tPlus else fun _=>[]
theorem outputHot_rep (k:Kind):WRep (outputHot k):=by
  cases k <;> simp [outputHot] <;> first | exact hotZero_rep _ tPlus_rep | exact ProducerBasic.const_rep []
theorem outputZeros_rep (k:Kind):WRep (outputZeros k):=by
  cases k <;> simp [outputZeros] <;> first | exact zeros_rep _ tPlus_rep | exact ProducerBasic.const_rep []

def initialFields (k:Kind):List (Word→Word):=
  [hotZero qPlus,hotZero nPlus]++List.replicate (tapes k) (hotZero tPlus)++
    List.replicate (tapes k) (zeros twiceT)++[outputHot k,outputZeros k]

theorem initialFields_rep (k:Kind) (f:Word→Word) (hf:f∈initialFields k):WRep f:=by
  simp [initialFields] at hf
  rcases hf with h|h|h|h|h|h
  · subst f;exact hotZero_rep _ qPlus_rep
  · subst f;exact hotZero_rep _ nPlus_rep
  · rw [h.2];exact hotZero_rep _ tPlus_rep
  · rw [h.2];exact zeros_rep _ twiceT_rep
  · subst f;exact outputHot_rep k
  · subst f;exact outputZeros_rep k

def initialRecord (k:Kind):Word→Word:=packFields (initialFields k)
theorem initialRecord_rep (k:Kind):WRep (initialRecord k):=
  packFields_rep _ (initialFields_rep k)

def initialCheck (k:Kind) (w:Word):Bool:=eqW (wireRecord k) (initialRecord k) w
theorem initialCheck_rep (k:Kind):BRep (initialCheck k):=
  eqW_rep _ _ (wireRecord_rep k) (initialRecord_rep k)

/-- The genuine running machine begins at state zero, physical heads
zero, true blank cells and no output. This holds on valid parsed code. -/
theorem initialRecord_exact (k:Kind) (C:Code) (F:Word) (T i:Nat) (w:Word)
    (hrows:C.rows≠[]):
    initialRecord k (data C.q F T w i)=
      encode (physicalFields (encodeWire k C.q F.length T (initial k (some C) T))) :=by
  let x:=data C.q F T w i
  have h0:nth 0 x=List.replicate C.q true:=nth_encode _ _ (by simp)
  have h1:nth 1 x=F:=nth_encode _ _ (by simp)
  have h2:nth 2 x=List.replicate T true:=nth_encode _ _ (by simp)
  have hq:(qPlus x).length=C.q+2:=by simp [qPlus,h0]
  have hn:(nPlus x).length=F.length+2:=by simp [nPlus,h1]
  have ht:(tPlus x).length=T+1:=by simp [tPlus,h2]
  have htw:(twiceT x).length=2*(T+1):=by simp [twiceT,mulWord_len,ht]
  have hQ:hotZero qPlus x=oneHot (C.q+2) 0:=by rw [hotZero_exact _ _ (by omega),hq]
  have hN:hotZero nPlus x=oneHot (F.length+2) 0:=by rw [hotZero_exact _ _ (by omega),hn]
  have hT:hotZero tPlus x=oneHot (T+1) 0:=by rw [hotZero_exact _ _ (by omega),ht]
  have hzeros:zeros twiceT x=List.replicate (2*(T+1)) false:=by simp [zeros,htw]
  have hcell: ((List.replicate (T+1) 0).map (beBits 2)).flatten=List.replicate (2*(T+1)) false:=by
    rw [List.map_replicate]
    have he:beBits 2 0=[false,false]:=by decide
    rw [he]
    generalize T+1=m
    induction m with
    | zero=>rfl
    | succ m ih=>simp [List.replicate_succ,ih,Nat.mul_succ,List.replicate_add]
  change initialRecord k x=_
  unfold initialRecord packFields initialFields physicalFields
  simp [List.map_append,List.map_replicate,hQ,hN,hT,hzeros,encodeWire,initial,hrows,hcell,outputHot,outputZeros,zeros,ht]
  have hcell': (List.replicate (T+1) (beBits 2 0)).flatten=List.replicate (2*(T+1)) false:=by simpa [List.map_replicate] using hcell
  cases k <;> simp [hT,ht,htw,hcell',zeros,outputHot,outputZeros]

theorem physicalFields_injective (k:Kind) (q n T:Nat) (a b:WireRow)
    (ha:(wireCodec k q n T).good a) (hb:(wireCodec k q n T).good b)
    (h:physicalFields a=physicalFields b):a=b:=by
  have he:(wireCodec k q n T).encode a=(wireCodec k q n T).encode b:=by
    rw [physicalFields_flatten _ _ _ _ _ ha,physicalFields_flatten _ _ _ _ _ hb,h]
  have h1:=((wireCodec k q n T).exact_decode _ _).mpr ⟨ha,rfl⟩
  have h2:=((wireCodec k q n T).exact_decode _ _).mpr ⟨hb,rfl⟩
  rw [he,h2] at h1
  exact (Option.some.inj h1).symm

theorem initialCheck_exact (k:Kind) (C:Code) (F:Word) (T:Nat) (w:Word)
    (R:List Word) (Z:List WireRow) (h:unpackTrace k C.q F.length T w=some (R,Z))
    (hrows:C.rows≠[]):
    initialCheck k (data C.q F T w 0)=true ↔
      Z.getD 0 (encodeWire k C.q F.length T (initial k none T))=
      encodeWire k C.q F.length T (initial k (some C) T) :=by
  rw [initialCheck,eqW_exact,wireRecord_exact k C.q F T 0 w R Z h (by omega),
    initialRecord_exact _ _ _ _ _ _ hrows]
  let z:=Z.getD 0 (encodeWire k C.q F.length T (initial k none T))
  let c0:=encodeWire k C.q F.length T (initial k (some C) T)
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hZ:(listCodec (wireCodec k C.q F.length T) (T+1)).good Z:=hg.2
  obtain ⟨hlen,hgood⟩:=(listCodec_good _ _ _).mp hZ
  have hmem:z∈Z:=by
    change Z.getD 0 (encodeWire k C.q F.length T (initial k none T))∈Z
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega:0<Z.length)]
    simp
  have hz:(wireCodec k C.q F.length T).good z:=hgood _ hmem
  have hc:(wireCodec k C.q F.length T).good c0:=encodeWire_packable (initial_inv k (some C) F T) (by omega)
  change encode (physicalFields z)=encode (physicalFields c0) ↔ z=c0
  constructor
  · intro he
    have hp:=congrArg ConePack.decode he
    simp [decode_complete] at hp
    exact physicalFields_injective _ _ _ _ _ _ hz hc hp
  · intro he;rw [he]

#print axioms initialRecord_rep
#print axioms initialCheck_rep
#print axioms initialRecord_exact
#print axioms physicalFields_injective
#print axioms initialCheck_exact
end ATG.PaperII.PCMInitialWire
