import PaperIIProducerTraceReduction
/-! Exact flattened wire layout of the remaining fixed trace emitter.
There are no hidden length delimiters in packedCodec: the rank prefix
is a fixed literal word, then each actual chronological row's one-hot
state/input/work heads, trit data, and search output fields in order,
and one final marker. This identifies precisely what the physical
emitter must produce. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.ProducerTraceLayout
open PaperI.Native
open ProducerTraceReduction (traceFunction)
open ATG.PaperII.Loader (Legal serialize_exact)

theorem list_flat {α:Type} (A:Codec α) (xs:List α) (n:Nat) (hn:xs.length=n) :
    (listCodec A n).encode xs=xs.flatMap A.encode := by
  subst n
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp [listCodec,consCodec,ih]

theorem flat_bits (xs:List Bits) (n w:Nat) (hn:xs.length=n):
    (listCodec (bitsCodec w) n).encode xs=xs.flatten := by
  rw [list_flat _ _ _ hn]
  simp [bitsCodec,List.flatMap]

theorem flatMap_eq {α β:Type} (xs:List α) (f g:α→List β) (h:∀ x∈xs,f x=g x) :
    xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.flatMap_cons]
    rw [h x (by simp),ih (fun y hy=>h y (by simp [hy]))]

theorem flat_cells (xs:List (List Bits)) (m n:Nat) (hm:xs.length=m) (hn:∀ ys∈xs,ys.length=n):
    (listCodec (listCodec (bitsCodec 2) n) m).encode xs=xs.flatMap List.flatten := by
  rw [list_flat _ _ _ hm]
  apply flatMap_eq
  intro ys hy
  exact flat_bits ys n 2 (hn ys hy)

def rowBits (w:WireRow):Bits:=
  w.state++w.inputHead++w.workHeads.flatten++(w.workCells.flatMap List.flatten)++w.outLength++w.outBits

theorem flat_wire (k:Kind) (q n T:Nat) (w:WireRow) (h:(wireCodec k q n T).good w):
    (wireCodec k q n T).encode w=rowBits w := by
  obtain ⟨_,_,hh,_,hc,hcells,_,_⟩:=(wireCodec_good k q n T w).mp h
  change w.state++(w.inputHead++((listCodec (bitsCodec (T+1)) (tapes k)).encode w.workHeads++
    ((listCodec (listCodec (bitsCodec 2) (T+1)) (tapes k)).encode w.workCells++(w.outLength++w.outBits))))=rowBits w
  unfold rowBits
  rw [flat_bits _ _ _ hh,flat_cells _ _ _ hc (fun ys hy=>(hcells ys hy).1)]
  simp [List.append_assoc]

theorem flat_pack (k:Kind) (q n T:Nat) (Z:List WireRow)
    (hZ:Z.length=T+1) (hgood:∀ z∈Z,(wireCodec k q n T).good z) :
    packTrace k q n T (rankRows q) Z=mark ((rankRows q).flatten++Z.flatMap rowBits) := by
  unfold packTrace packedCodec
  change mark ((listCodec (bitsCodec (width q)) (q+2)).encode (rankRows q)++
    (listCodec (wireCodec k q n T) (T+1)).encode Z)=_
  rw [flat_bits _ _ _ (by simp [rankRows]),list_flat _ _ _ hZ]
  congr 2
  apply flatMap_eq
  intro z hz
  exact flat_wire _ _ _ _ _ (hgood z hz)

theorem actual_layout (k:Kind) (C:Code) (d:Nat) (hC:Legal k C) (X:Word) :
    let t:=(X.length+2)^d
    let Z:=makeChain (step k (some C) X) (initial k (some C) t) t
    traceFunction k C d X=mark ((rankRows C.q).flatten++
      (Z.map (encodeWire k C.q X.length t)).flatMap rowBits) := by
  intro t Z
  have hz:checkRows k (some C) X t Z=true:=(checkRows_exact _ _ _ _ _).mpr
    ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hl:Z.length=t+1:=makeChain_length _ _ _
  have hp:=serialize_exact k C hC
  have hg:∀ w∈Z.map (encodeWire k C.q X.length t),(wireCodec k C.q X.length t).good w:=by
    intro w hw
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hw
    obtain ⟨i,hi⟩:=List.mem_iff_getElem?.mp hc
    have hi':i<Z.length:=by obtain ⟨h,_⟩:=List.getElem?_eq_some_iff.mp hi;exact h
    have hc':Z.getD i (initial k (some C) t)=c:=by simp [List.getD_eq_getElem?_getD,hi]
    have hInv:=checked_trace_inv hp hz i (by omega)
    rw [hc'] at hInv
    exact encodeWire_packable hInv (by omega)
  change packTrace k C.q X.length t (rankRows C.q) (Z.map (encodeWire k C.q X.length t))=_
  exact flat_pack _ _ _ _ _ (by simp [hl]) hg
def rowStream (k:Kind) (C:Code) (d:Nat):Word→Word:=fun X=>
  let t:=(X.length+2)^d
  let Z:=makeChain (step k (some C) X) (initial k (some C) t) t
  (Z.map (encodeWire k C.q X.length t)).flatMap rowBits

/-- This is the residual native computational task; all fixed rank
prefix, final marker, certificate fields and payload assembly are
already actual native closures. -/
def FixedRows : Prop:=∀ k C d,Legal k C→PCMKernelClosure.WRep (rowStream k C d)

theorem trace_from_rows (h:FixedRows):ProducerTraceReduction.FixedTrace:=by
  intro k C d hC
  have hr:=h k C d hC
  have hc:=ProducerBasic.const_rep (rankRows C.q).flatten
  have hApp:=ProducerClockFields.append_rep _ _ hc hr
  have hMark:=PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep hApp
  have he:traceFunction k C d=(fun X=>mark ((rankRows C.q).flatten++rowStream k C d X)):=by
    funext X
    exact actual_layout k C d hC X
  rw [he]
  exact hMark

theorem producer_from_rows (h:FixedRows):∀ r,PCMKernelClosure.WRep (PCMKernelClosure.makeKernel r):=
  ProducerTraceReduction.producer_from_trace (trace_from_rows h)
#print axioms list_flat
#print axioms flat_bits
#print axioms flatMap_eq
#print axioms flat_cells
#print axioms flat_wire
#print axioms flat_pack
#print axioms actual_layout
#print axioms trace_from_rows
#print axioms producer_from_rows
end ATG.PaperII.ProducerTraceLayout
