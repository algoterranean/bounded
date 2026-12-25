import PaperIIPCMGlobalTraceCore
import PaperIIPCMDecodeStateLink
import PaperIIPCMRecordWireInverse
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMGlobalTrace
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMTraceDims PCMWireFields PCMPermitTableAlgebra
open PCMRecordWireEnvelope PCMInitialWire PCMDecodeStateLink PCMRecordWireInverse

theorem ctx_fields (q:Nat) (F:Word) (T:Nat) (w R table:Word) (i:Nat):
    let y:=pairRaw (List.replicate i true) (ctx q F T w R table)
    contextField 0 y=List.replicate q true ∧ contextField 1 y=F ∧
    contextField 2 y=List.replicate T true ∧ contextField 3 y=w ∧
    contextField 4 y=R ∧ contextField 5 y=table ∧ left y=List.replicate i true:=by
  let x:=ctx q F T w R table
  have h0:nth 0 x=List.replicate q true:=nth_encode _ _ (by simp)
  have h1:nth 1 x=F:=nth_encode _ _ (by simp)
  have h2:nth 2 x=List.replicate T true:=nth_encode _ _ (by simp)
  have h3:nth 3 x=w:=nth_encode _ _ (by simp)
  have h4:nth 4 x=R:=nth_encode _ _ (by simp)
  have h5:nth 5 x=table:=nth_encode _ _ (by simp)
  let y:=pairRaw (List.replicate i true) x
  change contextField 0 y=_ ∧ contextField 1 y=_ ∧ contextField 2 y=_ ∧ contextField 3 y=_ ∧ contextField 4 y=_ ∧ contextField 5 y=_ ∧ left y=_
  simp only [y,contextField,left_pair,right_pair,h0,h1,h2,h3,h4,h5,true_and]

theorem indexed_data (q:Nat) (F:Word) (T:Nat) (w R table:Word) (i:Nat):
    let y:=pairRaw (List.replicate i true) (ctx q F T w R table)
    withIndex left y=data q F T w i ∧ withIndex indexNext y=data q F T w (i+1):=by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=ctx_fields q F T w R table i
  simp [withIndex,packFields,h0,h1,h2,h3,h6,indexNext,data,List.replicate_add]

theorem shape_input_exact (k:Kind) (q:Nat) (F:Word) (T:Nat) (w R table:Word) (i:Nat):
    shapeInput k (pairRaw (List.replicate i true) (ctx q F T w R table))=
    encode [List.replicate q true,List.replicate F.length true,List.replicate T true,
      wireRecord k (data q F T w i)] :=by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=ctx_fields q F T w R table i
  have hd:=(indexed_data q F T w R table i).1
  simp [shapeInput,packFields,h0,h1,h2,unaryOf,wireAt,hd]

theorem step_input_exact (k:Kind) (q:Nat) (F:Word) (T:Nat) (w R table:Word) (i:Nat):
    stepInput k (pairRaw (List.replicate i true) (ctx q F T w R table))=
    encode [F,R,table,wireRecord k (data q F T w i),
      wireRecord k (data q F T w (i+1)),List.replicate T true] :=by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩:=ctx_fields q F T w R table i
  obtain ⟨ha,hb⟩:=indexed_data q F T w R table i
  simp [stepInput,packFields,h1,h2,h4,h5,wireAt,ha,hb]

theorem zero_input_exact (q:Nat) (F:Word) (T:Nat) (w R table:Word):
    zeroInput (ctx q F T w R table)=data q F T w 0:=
  (indexed_data q F T w R table 0).1

theorem allShape_exact (k:Kind) (shape:Word→Bool) (q:Nat) (F:Word) (T:Nat)
    (w R table:Word) :
    checkAllShape k shape (ctx q F T w R table)=true ↔
    ∀ i≤T,shape (encode [List.replicate q true,List.replicate F.length true,List.replicate T true,
      wireRecord k (data q F T w i)])=true :=by
  have h2:nth 2 (ctx q F T w R table)=List.replicate T true:=nth_encode _ _ (by simp)
  rw [checkAllShape,allOf_exact,h2,List.length_replicate]
  simp [shape_input_exact]

theorem allSteps_exact (k:Kind) (q:Nat) (F:Word) (T:Nat) (w R table:Word):
    checkAllSteps k (ctx q F T w R table)=true ↔
    ∀ i<T,wireStepCheck k (encode [F,R,table,wireRecord k (data q F T w i),
      wireRecord k (data q F T w (i+1)),List.replicate T true])=true :=by
  have h2:nth 2 (ctx q F T w R table)=List.replicate T true:=nth_encode _ _ (by simp)
  have hb:(beforeBound (ctx q F T w R table)).length=T-1:=by rw [beforeBound,h2,predWord_unary,List.length_replicate]
  unfold checkAllSteps
  rw [Bool.or_eq_true,allOf_exact,h2,hb]
  simp only [id_eq,step_input_exact,beq_iff_eq]
  by_cases ht:T=0
  · simp [ht]
  · have hn:List.replicate T true≠[]:=by simp [ht]
    simp only [hn,false_or]
    constructor
    · intro h i hi;exact h i (by omega)
    · intro h i hi;exact h i (by omega)

theorem decodeList_exists {α β:Type} (f:α→Option β) (xs:List α):
    (∃ ys,decodeList f xs=some ys) ↔ ∀ x∈xs,(f x).isSome=true :=by
  induction xs with
  | nil=>simp [decodeList]
  | cons a xs ih=>
    constructor
    · rintro ⟨ys,h⟩
      cases ha:f a with
      | none=>simp [decodeList,ha,Bind.bind,Option.bind] at h
      | some b=>
        cases ht:decodeList f xs with
        | none=>simp [decodeList,ha,ht,Bind.bind,Option.bind] at h
        | some bs=>
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hm
          · simp [ha]
          · exact ih.mp ⟨bs,ht⟩ _ hm
    · intro h
      obtain ⟨b,hb⟩:=Option.isSome_iff_exists.mp (h a (by simp))
      obtain ⟨bs,hbs⟩:=ih.mpr (fun x hx=>h x (by simp [hx]))
      exact ⟨b::bs,by simp [decodeList,hb,hbs,Bind.bind,Option.bind]⟩

theorem chain_indexed (f:Config→Config) (L:List Config) (d:Config):
    Chain f L ↔ ∀ i, i+1<L.length → L.getD (i+1) d=f (L.getD i d) :=by
  induction L with
  | nil=>simp [Chain]
  | cons a L ih=>
    cases L with
    | nil=>simp [Chain]
    | cons b L=>
      rw [Chain]
      constructor
      · rintro ⟨hab,hC⟩ i hi
        cases i with
        | zero=>simpa using hab
        | succ i=>
          have ht:i+1<(b::L).length:=by simp at hi ⊢;omega
          simpa using (ih.mp hC i ht)
      · intro h
        refine ⟨by simpa using h 0 (by simp),ih.mpr ?_⟩
        intro i hi
        have ht:i+1+1<(a::b::L).length:=by simp at hi ⊢;omega
        simpa [Nat.add_assoc] using h (i+1) ht

/-- Exact general local obligations for the two small native row
operations. The actual native compiler is separate; this theorem
never assumes the global trace correctness it proves. -/
def ShapeExact (k:Kind) (shape:Word→Bool):Prop:=
  ∀ q n T (z:WireRow), (wireCodec k q n T).good z → (shape (encode [List.replicate q true,List.replicate n true,
    List.replicate T true,encode (physicalFields z)])=true ↔ (decodeWire k q n T z).isSome=true)

def StepExact (k:Kind):Prop:=
  ∀ (C:Code) (E F:Word) (T:Nat) (z z':WireRow) (c d:Config),
    parseMarked k E=some C →
    decodeWire k C.q F.length T z=some c →
    decodeWire k C.q F.length T z'=some d →
    (wireStepCheck k (encode [F,encode (rankRows C.q),
      encode (C.rows.map (PCMRecordCanonical.codeRecord C.q)),
      encode (physicalFields z),encode (physicalFields z'),List.replicate T true])=true ↔
       d=step k (some C) F c)

/-- The exact original local chronology from the native aggregate on
a legal table, successful physical codec and canonical (validated) rank
and code tables. -/
theorem traceCheck_decoded (k:Kind) (shape:Word→Bool) (hshape:ShapeExact k shape) (hstep:StepExact k)
    (E F w:Word) (C:Code) (T:Nat) (R:List Word) (Z:List WireRow)
    (hC:parseMarked k E=some C) (hU:unpackTrace k C.q F.length T w=some (R,Z)):
    traceCheck k shape (ctx C.q F T w (encode (rankRows C.q))
      (encode (C.rows.map (PCMRecordCanonical.codeRecord C.q))))=true ↔
    ∃ cs,decodeList (decodeWire k C.q F.length T) Z=some cs ∧ RowsSem k (some C) F T cs :=by
  let ranks:=encode (rankRows C.q)
  let table:=encode (C.rows.map (PCMRecordCanonical.codeRecord C.q))
  let defWire:=encodeWire k C.q F.length T (initial k none T)
  let defCfg:=initial k (some C) T
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp hU
  have hZ:(listCodec (wireCodec k C.q F.length T) (T+1)).good Z:=hg.2
  have hlen:Z.length=T+1:=((listCodec_good _ _ _).mp hZ).1
  have hrows:C.rows≠[]:=by
    have hq:0<C.q:=(parseMarked_exact hC).choose_spec.2.1
    have hsc:0<scans k:=by cases k <;> decide
    have hl: C.rows.length=C.q*scans k:=(parseMarked_rows hC).1
    intro hn
    rw [hn,List.length_nil] at hl
    exact (Nat.ne_of_gt (Nat.mul_pos hq hsc)) hl.symm
  have hshapeActual:∀ i≤T,
      shape (encode [List.replicate C.q true,List.replicate F.length true,List.replicate T true,
      wireRecord k (data C.q F T w i)])=true ↔
      (decodeWire k C.q F.length T (Z.getD i defWire)).isSome=true :=by
    intro i hi
    rw [wireRecord_exact _ _ _ _ _ _ _ _ hU hi]
    have hzmem:Z.getD i defWire∈Z:=PaperI.Native.getD_mem (xs:=Z) (i:=i) (by omega)
    exact hshape _ _ _ _ (((listCodec_good _ _ _).mp hZ).2 _ hzmem)
  have hfullShape:traceShape k (data C.q F T w 0)=true:=by rw [packed_shape,hU];rfl
  rw [traceCheck,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,zero_input_exact,hfullShape]
  simp only [true_and]
  rw [initialCheck_exact k C F T w R Z hU hrows,allShape_exact,allSteps_exact]
  constructor
  · rintro ⟨⟨hinit,hall⟩,hsteps⟩
    have hD:∀ z∈Z,(decodeWire k C.q F.length T z).isSome=true:=by
      intro z hz
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.mp hz
      have hi':i≤T:=by omega
      have hd:Z.getD i defWire=Z[i]:=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      rw [←hd]
      exact (hshapeActual i hi').mp (hall i hi')
    obtain ⟨cs,hcs⟩:=(decodeList_exists _ _).mpr hD
    obtain ⟨hcl,hget⟩:=decodeList_get _ _ _ hcs
    have hget' (i:Nat) (hi:i≤T):
        decodeWire k C.q F.length T (Z.getD i defWire)=some (cs.getD i defCfg):=hget i (by omega) _ _
    have hcinit:cs.getD 0 defCfg=defCfg:=by
      have hd:=hget' 0 (by omega)
      rw [hinit] at hd
      have hc:=decodeWire_encode (initial_inv k (some C) F T) (by omega:0≤T)
        (fun _=>origin_initial k (some C) T|>.2.2.2)
      change decodeWire k C.q F.length T (encodeWire k C.q F.length T defCfg)=some defCfg at hc
      rw [hc] at hd
      exact (Option.some.inj hd).symm
    have hhead:cs.head?=some defCfg:=by
      cases cs with
      | nil=>simp at hcl;omega
      | cons a as=>simpa using hcinit
    have hchain:Chain (step k (some C) F) cs:=(chain_indexed _ _ defCfg).mpr (fun i hi=>by
      have hi':i<T:=by omega
      have hs:=hsteps i hi'
      rw [wireRecord_exact _ _ _ _ _ _ _ _ hU (by omega),
        wireRecord_exact _ _ _ _ _ _ _ _ hU (by omega)] at hs
      exact (hstep C E F T _ _ _ _ hC (hget' i (by omega)) (hget' (i+1) (by omega))).mp hs)
    exact ⟨cs,hcs,by exact ⟨by omega,hhead,hchain⟩⟩
  · rintro ⟨cs,hcs,hsem⟩
    obtain ⟨hcl,hget⟩:=decodeList_get _ _ _ hcs
    have hget' (i:Nat) (hi:i≤T):
        decodeWire k C.q F.length T (Z.getD i defWire)=some (cs.getD i defCfg):=hget i (by omega) _ _
    have hcinit:cs.getD 0 defCfg=defCfg:=by
      have hh:=hsem.2.1
      cases cs with
      | nil=>simp at hh
      | cons a as=>simpa using hh
    have hinit:Z.getD 0 defWire=encodeWire k C.q F.length T defCfg:=by
      have hz:=hget' 0 (by omega)
      rw [hcinit] at hz
      exact (decodeWire_inverse _ _ _ _ _ _ hz).1
    refine ⟨⟨hinit,fun i hi=>(hshapeActual i hi).mpr (by rw [hget' i hi];rfl)⟩,?_⟩
    intro i hi
    rw [wireRecord_exact _ _ _ _ _ _ _ _ hU (by omega),
      wireRecord_exact _ _ _ _ _ _ _ _ hU (by omega)]
    apply (hstep C E F T _ _ _ _ hC (hget' i (by omega)) (hget' (i+1) (by omega))).mpr
    exact (chain_indexed _ _ defCfg).mp hsem.2.2 i (by have :=hsem.1;omega)

#print axioms ctx_fields
#print axioms indexed_data
#print axioms shape_input_exact
#print axioms step_input_exact
#print axioms zero_input_exact
#print axioms allShape_exact
#print axioms allSteps_exact
#print axioms decodeList_exists
#print axioms chain_indexed
#print axioms traceCheck_decoded
end ATG.PaperII.PCMGlobalTrace
