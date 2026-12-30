import PhysicalSourceFlag
/-! Exact variable-input flag table serialization, with explicit
destination width change and original physical row slicing.
This is the mathematical word transformation whose native WRep
realization is studied separately. -/
namespace ATG.PaperII.FlaggedWire1325
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.PhysicalSourceFlag1300

def widenRow (q:Nat) (w:Bits):Bits:=
  beBits (width (q+2)) (beValue (w.take (width q))) ++ w.drop (width q)

theorem widenRow_exact (q:Nat) (r:Row) (hr:rowOK .search q r=true):
    widenRow q (rowBits .search q r)=rowBits .search (q+2) r:=by
  have hDest:r.dest≤q+1:=((rowOK_iff _ _ _).mp hr).1
  unfold widenRow
  have htake:(rowBits .search q r).take (width q)=beBits (width q) r.dest:=by
    unfold rowBits
    calc
      _ = (beBits (width q) r.dest ++ blocks (beBits 2) r.actions).take
          (beBits (width q) r.dest).length := by rw [beBits_length]
      _ = _ := List.take_left
  have hdrop:(rowBits .search q r).drop (width q)=blocks (beBits 2) r.actions:=by
    unfold rowBits
    calc
      _ = (beBits (width q) r.dest ++ blocks (beBits 2) r.actions).drop
          (beBits (width q) r.dest).length := by rw [beBits_length]
      _ = _ := List.drop_left
  rw [htake,hdrop,beBits_value _ _ (Nat.lt_of_le_of_lt hDest (width_bound q))]
  rfl

def widenBody (q:Nat) (D:Bits):Bits:=
  ((List.range (q*36)).map (fun j=>widenRow q ((D.drop (j*rowWidth .search q)).take (rowWidth .search q)))).flatten

theorem widenBody_exact (H:Code) (hH:Legal .search H):
    widenBody H.q (bodyBits .search H.q H.rows)=bodyBits .search (H.q+2) H.rows:=by
  have hlen:H.rows.length=H.q*36:=by simpa [search_scans] using hH.2.1
  have hR (r:Row)(hr:r∈H.rows):(rowBits .search H.q r).length=rowWidth .search H.q:=
    rowBits_length _ _ _ (hH.2.2 _ hr)
  unfold widenBody bodyBits
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp [hlen]
  · intro j hj hj'
    have hi:j<H.rows.length:=by simp at hj;omega
    rw [List.getElem_map,List.getElem_range,List.getElem_map]
    rw [blocks_chunk _ _ _ _ hR hi (defaultRow H.q),
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact widenRow_exact _ _ (hH.2.2 _ (List.getElem_mem hi))

def tailBody (q:Nat):Bits:=
  bodyBits .search (q+2) (flagBlock q true++flagBlock q false)

def serializeBody (q:Nat) (D:Bits):Bits:=
  mark (List.replicate (q+2) true++[false]++widenBody q D++tailBody q)

/-- Actual new marked descriptor, re-encoding original destination
fields at the new width; logical original row objects remain unchanged. -/
theorem serializeBody_exact (H:Code) (hH:Legal .search H):
    serializeBody H.q (bodyBits .search H.q H.rows)=markedCode .search (flagged H):=by
  rw [serializeBody,widenBody_exact H hH]
  simp [markedCode,flagged,bodyBits,blocks,tailBody,List.map_append,List.flatten_append,List.append_assoc]

/-- Read actual variable source code header/body, no access to the
chosen decoded row objects in the implementation of this function. -/
def wire (E:Bits):Bits:=
  match unmark E with
  | none=>[]
  | some w=>match header w with
    | none=>[]
    | some (q,D)=>serializeBody q D

theorem wire_exact (H:Code) (hH:Legal .search H):
    wire (markedCode .search H)=markedCode .search (flagged H):=by
  unfold wire
  have he:unmark (markedCode .search H)=some (List.replicate H.q true++false::bodyBits .search H.q H.rows):=
    unmark_mark _
  rw [he]
  change (match header (List.replicate H.q true++false::bodyBits .search H.q H.rows) with
    | none=>[] | some (q,D)=>serializeBody q D)=_
  rw [header_write]
  exact serializeBody_exact H hH

theorem wire_parse (H:Code) (hH:Legal .search H):
    parseMarked .search (wire (markedCode .search H))=some (flagged H):=by
  rw [wire_exact H hH]
  exact flagged_parse H hH

/-! The following four foundational word lemmas are copied exactly
from the pinned PCMCodeTable and ControllerPreCompose1068, replacing
only their Word alias and the module-local lemma reference. They are
replayed here against Std and the original native serialization model. -/
theorem beValue_inj_width (a b:Bits) (h:a.length=b.length) (hv:beValue a=beValue b):a=b:=by
  induction a generalizing b with
  | nil=>exact (List.length_eq_zero_iff.mp (by simpa using h.symm)).symm
  | cons x a ih=>
    cases b with
    | nil=>simp at h
    | cons y b=>
      have he:a.length=b.length:=by simpa using h
      have ha:=beValue_bound a
      have hb:=beValue_bound b
      rw [he] at ha
      cases x <;> cases y <;> simp [beValue,bitNat,he] at hv ⊢
      · exact ih _ he hv
      · omega
      · omega
      · exact ih _ he (by omega)

theorem beBits_roundtrip (a:Bits):beBits a.length (beValue a)=a:=by
  apply beValue_inj_width
  · exact beBits_length _ _
  · exact beBits_value _ _ (beValue_bound a)

theorem partition_exact (w:Bits)(n b:Nat)(h:w.length=n*b):
    ((List.range n).map (fun i=>(w.drop (i*b)).take b)).flatten=w:=by
  induction n generalizing w with
  | zero => simp at h; simp [h]
  | succ n ih =>
    have hd:(w.drop b).length=n*b:=by rw [List.length_drop,h,Nat.succ_mul];omega
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.flatten_cons]
    simp only [Nat.zero_mul,List.drop_zero,Function.comp_def,Nat.succ_mul]
    have hs: (List.range n).map (fun i=> (w.drop (i*b+b)).take b)=
      (List.range n).map (fun i=> ((w.drop b).drop (i*b)).take b):=by
      apply List.map_congr_left
      intro i hi
      rw [List.drop_drop,Nat.add_comm]
    rw [hs,ih _ hd,List.take_append_drop]

theorem literal_row_reencode (k:Kind)(q:Nat)(a:Bits)(h:a.length=rowWidth k q):
    rowBits k q ⟨beValue (a.take (width q)),(List.range (fields k)).map
      (fun j=>beValue ((a.drop (width q+2*j)).take 2))⟩=a:=by
  have hd:(a.take (width q)).length=width q:=by rw [List.length_take,h,rowWidth];omega
  have ht:(a.drop (width q)).length=fields k*2:=by rw [List.length_drop,h,rowWidth];omega
  have h1:beBits (width q) (beValue (a.take (width q)))=a.take (width q):=by
    simpa only [hd] using beBits_roundtrip (a.take (width q))
  unfold rowBits blocks
  simp only [List.map_map,Function.comp_def,h1]
  have he: (List.range (fields k)).map (fun j=>beBits 2 (beValue ((a.drop (width q+2*j)).take 2)))=
    (List.range (fields k)).map (fun j=>((a.drop (width q)).drop (j*2)).take 2):=by
    apply List.map_congr_left
    intro j hj
    have hj':j<fields k:=List.mem_range.mp hj
    have hl:((a.drop (width q+2*j)).take 2).length=2:=by
      rw [List.length_take,List.length_drop,h,rowWidth];omega
    rw [List.drop_drop,Nat.mul_comm j 2]
    simpa only [hl] using beBits_roundtrip ((a.drop (width q+2*j)).take 2)
  rw [he,partition_exact _ _ _ ht,List.take_append_drop]

theorem parsed_exact (k:Kind)(E:Bits)(C:Code)(h:parseMarked k E=some C):
    E=markedCode k C:=by
  obtain ⟨D,hE,hq,hD,hR,hall⟩:=parseMarked_exact h
  have hc:bodyBits k C.q C.rows=D:=by
    rw [hR]
    unfold bodyBits blocks bodyRows
    rw [List.map_map]
    have he:(List.range (C.q*scans k)).map (rowBits k C.q ∘ rowFrom k C.q D)=
      (List.range (C.q*scans k)).map (fun i=>(D.drop (i*rowWidth k C.q)).take (rowWidth k C.q)):=by
      apply List.map_congr_left
      intro i hi
      have hi':i<C.q*scans k:=List.mem_range.mp hi
      have hl:((D.drop (i*rowWidth k C.q)).take (rowWidth k C.q)).length=rowWidth k C.q:=by
        rw [List.length_take,List.length_drop,hD]
        have hm:(i+1)*rowWidth k C.q≤(C.q*scans k)*rowWidth k C.q:=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul,Nat.one_mul] at hm
        omega
      exact literal_row_reencode _ _ _ hl
    rw [he,partition_exact _ _ _ hD]
  rw [hE,markedCode,hc]

/-- Exact input formulation for arbitrary physically parsed legal source
wire rather than only a supplied formatted markedCode. -/
theorem wire_parse_arbitrary (E:Bits) (H:Code) (h:parseMarked .search E=some H):
    wire E=markedCode .search (flagged H) ∧ parseMarked .search (wire E)=some (flagged H):=by
  obtain ⟨D,hE,hq,hD,hR,hrows⟩:=parseMarked_exact h
  have hL:Legal .search H:=⟨hq,(parseMarked_rows h).1,hrows⟩
  have hEq:E=markedCode .search H:=parsed_exact _ _ _ h
  rw [hEq]
  exact ⟨wire_exact H hL,wire_parse H hL⟩


def test (q dest bit:Nat):Bool:=
  let H:=CappedSourceResult1292.simpleSearch q dest bit
  decide (wire (markedCode .search H)=markedCode .search (flagged H) ∧
    parseMarked .search (wire (markedCode .search H))=some (flagged H))

-- Cases where width(q+2)>width(q), as well as unchanged width.
#eval test 1 1 2
#eval test 1 2 0
#eval test 2 3 1
#eval test 3 3 2
#eval test 5 6 1
#eval test 6 6 2
#eval test 9 10 0
#eval test 13 14 2
example:test 1 1 2=true:=by native_decide
example:test 1 2 0=true:=by native_decide
example:test 2 3 1=true:=by native_decide
example:test 3 3 2=true:=by native_decide
example:test 5 6 1=true:=by native_decide
example:test 6 6 2=true:=by native_decide
example:test 9 10 0=true:=by native_decide
example:test 13 14 2=true:=by native_decide
example:wire []=[]:=by native_decide

#print axioms widenRow_exact
#print axioms widenBody_exact
#print axioms wire_exact
#print axioms wire_parse_arbitrary
end ATG.PaperII.FlaggedWire1325
