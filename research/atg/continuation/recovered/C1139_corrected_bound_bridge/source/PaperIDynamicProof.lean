import PaperIRankFormula

/-! Exact packed-coordinate extraction for the literal native dynamic
formula. Every bit theorem below addresses the actual previous codec,
not a substitute layout. -/
namespace PaperI.DynamicProof
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula

theorem append_getD_left {α : Type} (a b : List α) (d : α) {j : Nat} (hj : j<a.length) :
    (a++b).getD j d=a.getD j d := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]

theorem append_getD_right {α : Type} (a b : List α) (d : α) (j : Nat) :
    (a++b).getD (a.length+j) d=b.getD j d := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

def stateWidth (q : Nat) := q+2
def inWidth (n : Nat) := n+2
def headWidth (k : Kind) (T : Nat) := tapes k*(T+1)
def cellWidth (k : Kind) (T : Nat) := tapes k*((T+1)*2)
def rowBase (k : Kind) (q n T i : Nat) :=
  (q+2)*width q+i*(wireCodec k q n T).size
def headBase (q n : Nat) := stateWidth q+inWidth n
def cellBase (k : Kind) (q n T : Nat) := headBase q n+headWidth k T
def outBase (k : Kind) (q n T : Nat) := cellBase k q n T+cellWidth k T

def headsCodec (k : Kind) (T : Nat) := listCodec (bitsCodec (T+1)) (tapes k)
def cellsCodec (k : Kind) (T : Nat) := listCodec (listCodec (bitsCodec 2) (T+1)) (tapes k)

theorem wireEncode_layout (k : Kind) (q n T : Nat) (z : WireRow) :
    (wireCodec k q n T).encode z =
      z.state ++ (z.inputHead ++ ((headsCodec k T).encode z.workHeads ++
        ((cellsCodec k T).encode z.workCells ++ (z.outLength ++ z.outBits)))) := rfl

theorem packed_row_bit {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec k q n T).good (R,Z)) (d : WireRow)
    {i j : Nat} (hi : i≤T) (hj : j<(wireCodec k q n T).size) :
    (packTrace k q n T R Z).getD (rowBase k q n T i+j) false =
      ((wireCodec k q n T).encode (Z.getD i d)).getD j false := by
  let A := listCodec (bitsCodec (width q)) (q+2)
  let B := listCodec (wireCodec k q n T) (T+1)
  have hr : A.good R := h.1
  have hz : B.good Z := h.2
  have hA : (A.encode R).length=(q+2)*width q := by
    rw [A.encode_size _ hr]; simp [A,listCodec_size,bitsCodec]
  have hB : (B.encode Z).length=(T+1)*(wireCodec k q n T).size := by
    rw [B.encode_size _ hz]; simp [B,listCodec_size]
  have hlt : i*(wireCodec k q n T).size+j<(B.encode Z).length := by
    rw [hB]
    calc
      i*(wireCodec k q n T).size+j < i*(wireCodec k q n T).size+(wireCodec k q n T).size :=
        Nat.add_lt_add_left hj _
      _ = (i+1)*(wireCodec k q n T).size := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ (T+1)*(wireCodec k q n T).size := Nat.mul_le_mul_right _ (by omega)
  change (mark (A.encode R ++ B.encode Z)).getD (rowBase k q n T i+j) false = _
  have hdata : rowBase k q n T i+j<(A.encode R ++ B.encode Z).length := by
    simp only [rowBase,List.length_append,hA];omega
  rw [mark_getD_data hdata]
  have he : rowBase k q n T i+j=(A.encode R).length+(i*(wireCodec k q n T).size+j) := by
    rw [hA];unfold rowBase;omega
  rw [he,append_getD_right]
  exact listCodec_getD (wireCodec k q n T) (T+1) Z hz d (by omega) hj

theorem row_good {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec k q n T).good (R,Z)) (d : WireRow) {i : Nat} (hi : i≤T) :
    (wireCodec k q n T).good (Z.getD i d) := by
  have hh := (listCodec_good (wireCodec k q n T) (T+1) Z).mp h.2
  exact hh.2 _ (getD_mem (by have := hh.1;omega))

theorem wire_state_bit {k : Kind} {q n T : Nat} {z : WireRow}
    (hz : (wireCodec k q n T).good z) {s : Nat} (hs : s<q+2) :
    ((wireCodec k q n T).encode z).getD s false=z.state.getD s false := by
  have h := (wireCodec_good k q n T z).mp hz
  rw [wireEncode_layout]
  exact append_getD_left _ _ _ (by rw [h.1];exact hs)

theorem wire_input_bit {k : Kind} {q n T : Nat} {z : WireRow}
    (hz : (wireCodec k q n T).good z) {s : Nat} (hs : s<n+2) :
    ((wireCodec k q n T).encode z).getD (stateWidth q+s) false=z.inputHead.getD s false := by
  have h := (wireCodec_good k q n T z).mp hz
  rw [wireEncode_layout]
  have he : stateWidth q=z.state.length := h.1.symm
  rw [he,append_getD_right]
  exact append_getD_left _ _ _ (by rw [h.2.1];exact hs)

theorem headCodec_good {k : Kind} {q n T : Nat} {z : WireRow}
    (hz : (wireCodec k q n T).good z) : (headsCodec k T).good z.workHeads := by
  have h := (wireCodec_good k q n T z).mp hz
  exact (listCodec_good _ _ _).mpr ⟨h.2.2.1,h.2.2.2.1⟩

theorem cellCodec_good {k : Kind} {q n T : Nat} {z : WireRow}
    (hz : (wireCodec k q n T).good z) : (cellsCodec k T).good z.workCells := by
  have h := (wireCodec_good k q n T z).mp hz
  exact (listCodec_good _ _ _).mpr ⟨h.2.2.2.2.1,
    fun xs hx => (listCodec_good _ _ _).mpr (h.2.2.2.2.2.1 xs hx)⟩

theorem headPart_length {k : Kind} {q n T : Nat} {z : WireRow}
    (hz : (wireCodec k q n T).good z) :
    ((headsCodec k T).encode z.workHeads).length=headWidth k T := by
  rw [(headsCodec k T).encode_size _ (headCodec_good hz)]
  simp [headsCodec,headWidth,listCodec_size,bitsCodec]

theorem cellPart_length {k : Kind} {q n T : Nat} {z : WireRow}
    (hz : (wireCodec k q n T).good z) :
    ((cellsCodec k T).encode z.workCells).length=cellWidth k T := by
  rw [(cellsCodec k T).encode_size _ (cellCodec_good hz)]
  simp [cellsCodec,cellWidth,listCodec_size,bitsCodec]

theorem wire_head_bit {k : Kind} {q n T : Nat} {z : WireRow}
    (hz : (wireCodec k q n T).good z) {j h : Nat} (hj : j<tapes k) (hh : h≤T) :
    ((wireCodec k q n T).encode z).getD (headBase q n+j*(T+1)+h) false=
      (z.workHeads.getD j []).getD h false := by
  have H := (wireCodec_good k q n T z).mp hz
  rw [wireEncode_layout]
  have he : headBase q n+j*(T+1)+h=z.state.length+(z.inputHead.length+(j*(T+1)+h)) := by
    unfold headBase stateWidth inWidth; omega
  rw [he,append_getD_right,append_getD_right]
  have hlt : j*(T+1)+h<((headsCodec k T).encode z.workHeads).length := by
    rw [headPart_length hz,headWidth]
    calc
      j*(T+1)+h < j*(T+1)+(T+1) := Nat.add_lt_add_left (by omega) _
      _ = (j+1)*(T+1) := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ tapes k*(T+1) := Nat.mul_le_mul_right _ (by omega)
  rw [append_getD_left _ _ _ hlt]
  exact listCodec_getD (bitsCodec (T+1)) (tapes k) z.workHeads (headCodec_good hz) [] hj (by change h<T+1;omega)

theorem wire_cell_bit {k : Kind} {q n T : Nat} {z : WireRow}
    (hz : (wireCodec k q n T).good z) {j x a : Nat} (hj : j<tapes k) (hx : x≤T) (ha : a<2) :
    ((wireCodec k q n T).encode z).getD (cellBase k q n T+2*(j*(T+1)+x)+a) false=
      ((z.workCells.getD j []).getD x []).getD a false := by
  have H := (wireCodec_good k q n T z).mp hz
  rw [wireEncode_layout]
  have he : cellBase k q n T+2*(j*(T+1)+x)+a =
    z.state.length+(z.inputHead.length+(((headsCodec k T).encode z.workHeads).length+
      (j*((T+1)*2)+(x*2+a)))) := by
    rw [headPart_length hz]
    unfold cellBase headBase stateWidth inWidth headWidth
    rw [H.1,H.2.1,Nat.mul_comm 2 (j*(T+1)+x),Nat.add_mul,Nat.mul_assoc]
    omega
  rw [he,append_getD_right,append_getD_right,append_getD_right]
  have hin : x*2+a<(T+1)*2 := by omega
  have hlt : j*((T+1)*2)+(x*2+a)<((cellsCodec k T).encode z.workCells).length := by
    rw [cellPart_length hz,cellWidth]
    calc
      j*((T+1)*2)+(x*2+a) < j*((T+1)*2)+(T+1)*2 := Nat.add_lt_add_left hin _
      _ = (j+1)*((T+1)*2) := by exact (Nat.succ_mul j ((T+1)*2)).symm
      _ ≤ tapes k*((T+1)*2) := Nat.mul_le_mul_right _ (by omega)
  rw [append_getD_left _ _ _ hlt]
  let A := listCodec (bitsCodec 2) (T+1)
  have hA : A.size=(T+1)*2 := by simp [A,listCodec_size,bitsCodec]
  have hh := listCodec_getD A (tapes k) z.workCells (cellCodec_good hz) [] hj (j:=x*2+a)
    (by rw [hA];exact hin)
  rw [hA] at hh
  change ((listCodec A (tapes k)).encode z.workCells).getD _ false=_
  rw [hh]
  have hgood := (listCodec_good A (tapes k) z.workCells).mp (cellCodec_good hz)
  have ha' := hgood.2 (z.workCells.getD j []) (getD_mem (show j<z.workCells.length by have := hgood.1;omega))
  exact listCodec_getD (bitsCodec 2) (T+1) (z.workCells.getD j []) ha' [] (by omega) (by change a<2;exact ha)

theorem wire_outLen_bit {q n T : Nat} {z : WireRow}
    (hz : (wireCodec .search q n T).good z) {x : Nat} (hx : x≤T) :
    ((wireCodec .search q n T).encode z).getD (outBase .search q n T+x) false=
      z.outLength.getD x false := by
  have H := (wireCodec_good .search q n T z).mp hz
  rw [wireEncode_layout]
  have he : outBase .search q n T+x =
    z.state.length+(z.inputHead.length+(((headsCodec .search T).encode z.workHeads).length+
      (((cellsCodec .search T).encode z.workCells).length+x))) := by
    rw [headPart_length hz,cellPart_length hz]
    unfold outBase cellBase headBase stateWidth inWidth
    omega
  rw [he,append_getD_right,append_getD_right,append_getD_right,append_getD_right]
  exact append_getD_left _ _ _ (by rw [H.2.2.2.2.2.2.1];simp [outWidth];omega)

theorem wire_outBit_bit {q n T : Nat} {z : WireRow}
    (hz : (wireCodec .search q n T).good z) {x : Nat} (_hx : x≤T) :
    ((wireCodec .search q n T).encode z).getD (outBase .search q n T+(T+1)+x) false=
      z.outBits.getD x false := by
  have H := (wireCodec_good .search q n T z).mp hz
  rw [wireEncode_layout]
  have he : outBase .search q n T+(T+1)+x =
    z.state.length+(z.inputHead.length+(((headsCodec .search T).encode z.workHeads).length+
      (((cellsCodec .search T).encode z.workCells).length+(z.outLength.length+x)))) := by
    rw [headPart_length hz,cellPart_length hz,H.2.2.2.2.2.2.1]
    unfold outBase cellBase headBase stateWidth inWidth outWidth
    simp
    omega
  rw [he,append_getD_right,append_getD_right,append_getD_right,append_getD_right,append_getD_right]


theorem rowState_bound (k : Kind) (q n T s : Nat) (hs : s≤q+1) :
    s<(wireCodec k q n T).size := by rw [wireCodec_size];omega

theorem rowInput_bound (k : Kind) (q n T h : Nat) (hh : h≤n+1) :
    stateWidth q+h<(wireCodec k q n T).size := by
  rw [wireCodec_size];unfold stateWidth;omega

theorem rowHead_bound (k : Kind) (q n T j h : Nat) (hj : j<tapes k) (hh : h≤T) :
    headBase q n+j*(T+1)+h<(wireCodec k q n T).size := by
  rw [wireCodec_size]
  have hlt : j*(T+1)+h<tapes k*(T+1) := by
    calc
      j*(T+1)+h < j*(T+1)+(T+1) := Nat.add_lt_add_left (by omega) _
      _ = (j+1)*(T+1) := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ tapes k*(T+1) := Nat.mul_le_mul_right _ (by omega)
  rw [show (3*tapes k)*(T+1)=3*(tapes k*(T+1)) by rw [Nat.mul_assoc]]
  unfold headBase stateWidth inWidth
  omega

theorem rowCell_bound (k : Kind) (q n T j x a : Nat) (hj : j<tapes k) (hx : x≤T) (ha : a<2) :
    cellBase k q n T+2*(j*(T+1)+x)+a<(wireCodec k q n T).size := by
  rw [wireCodec_size]
  have hlt : j*(T+1)+x<tapes k*(T+1) := by
    calc
      j*(T+1)+x < j*(T+1)+(T+1) := Nat.add_lt_add_left (by omega) _
      _ = (j+1)*(T+1) := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ tapes k*(T+1) := Nat.mul_le_mul_right _ (by omega)
  rw [show (3*tapes k)*(T+1)=3*(tapes k*(T+1)) by rw [Nat.mul_assoc]]
  unfold cellBase headBase stateWidth inWidth headWidth
  omega

theorem rowOutLen_bound (q n T x : Nat) (hx : x≤T) :
    outBase .search q n T+x<(wireCodec .search q n T).size := by
  simp [wireCodec_size,outBase,cellBase,headBase,stateWidth,inWidth,headWidth,cellWidth,tapes,outWidth]
  omega

theorem rowOutBit_bound (q n T x : Nat) (hx : x≤T) :
    outBase .search q n T+(T+1)+x<(wireCodec .search q n T).size := by
  simp [wireCodec_size,outBase,cellBase,headBase,stateWidth,inWidth,headWidth,cellWidth,tapes,outWidth]
  omega

def dummyWire : WireRow := ⟨[],[],[],[],[],[]⟩

theorem packed_state_bit {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec k q n T).good (R,Z)) {i s : Nat} (hi : i≤T) (hs : s≤q+1) :
    (packTrace k q n T R Z).getD (rowBase k q n T i+s) false =
      (Z.getD i dummyWire).state.getD s false :=
  (packed_row_bit h dummyWire hi (rowState_bound k q n T s hs)).trans
    (wire_state_bit (row_good h dummyWire hi) (by omega))

theorem packed_input_bit {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec k q n T).good (R,Z)) {i s : Nat} (hi : i≤T) (hs : s≤n+1) :
    (packTrace k q n T R Z).getD (rowBase k q n T i+(stateWidth q+s)) false =
      (Z.getD i dummyWire).inputHead.getD s false :=
  (packed_row_bit h dummyWire hi (rowInput_bound k q n T s hs)).trans
    (wire_input_bit (row_good h dummyWire hi) (by omega))

theorem packed_head_bit {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec k q n T).good (R,Z)) {i j x : Nat} (hi : i≤T) (hj : j<tapes k) (hx : x≤T) :
    (packTrace k q n T R Z).getD (rowBase k q n T i+(headBase q n+j*(T+1)+x)) false =
      ((Z.getD i dummyWire).workHeads.getD j []).getD x false :=
  (packed_row_bit h dummyWire hi (rowHead_bound k q n T j x hj hx)).trans
    (wire_head_bit (row_good h dummyWire hi) hj hx)

theorem packed_cell_bit {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec k q n T).good (R,Z)) {i j x a : Nat} (hi : i≤T) (hj : j<tapes k) (hx : x≤T) (ha : a<2) :
    (packTrace k q n T R Z).getD (rowBase k q n T i+(cellBase k q n T+2*(j*(T+1)+x)+a)) false =
      (((Z.getD i dummyWire).workCells.getD j []).getD x []).getD a false :=
  (packed_row_bit h dummyWire hi (rowCell_bound k q n T j x a hj hx ha)).trans
    (wire_cell_bit (row_good h dummyWire hi) hj hx ha)

theorem packed_outLen_bit {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec .search q n T).good (R,Z)) {i x : Nat} (hi : i≤T) (hx : x≤T) :
    (packTrace .search q n T R Z).getD (rowBase .search q n T i+(outBase .search q n T+x)) false =
      (Z.getD i dummyWire).outLength.getD x false :=
  (packed_row_bit h dummyWire hi (rowOutLen_bound q n T x hx)).trans
    (wire_outLen_bit (row_good h dummyWire hi) hx)

theorem packed_outBit_bit {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (h : (packedCodec .search q n T).good (R,Z)) {i x : Nat} (hi : i≤T) (hx : x≤T) :
    (packTrace .search q n T R Z).getD (rowBase .search q n T i+(outBase .search q n T+(T+1)+x)) false =
      (Z.getD i dummyWire).outBits.getD x false :=
  (packed_row_bit h dummyWire hi (rowOutBit_bound q n T x hx)).trans
    (wire_outBit_bit (row_good h dummyWire hi) hx)


def rowEnv (q b n T i : Nat) : NEnv listModel := fun j =>
  if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else i

def rawShapeFormula (k : Kind) : Formula := dynShape k (free 4) 0

def HotBits (W : Bits) (base limit v : Nat) : Prop :=
  v≤limit ∧ ∀ j≤limit,bitAt W (base+j) ↔ j=v

def TwoLegal (W : Bits) (a : Nat) : Prop :=
  ¬(bitAt W a ∧ bitAt W (a+1))

def PackedShape (k : Kind) (q n T i : Nat) (W : Bits) : Prop :=
  let base := rowBase k q n T i
  (∃ s,HotBits W base (q+1) s) ∧
  (∃ h,HotBits W (base+stateWidth q) (n+1) h) ∧
  (∀ j<tapes k,
    (∃ h≤i,HotBits W (base+headBase q n+j*(T+1)) T h) ∧
    ∀ x≤T,TwoLegal W (base+cellBase k q n T+2*(j*(T+1)+x))) ∧
  (if k=.search then ∃ l≤i,HotBits W (base+outBase k q n T) T l ∧
    ∀ j≤T,l≤j→¬bitAt W (base+outBase k q n T+(T+1)+j) else True)

/-- Numeric row layout mirroring the literal syntax, with the supplied
rank width b as an ordinary parameter. -/
def rowBaseN (k : Kind) (q b n T i : Nat) :=
  (q+2)*b+i*(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
    (if k=.search then 2*(T+1) else 0))

theorem rowBaseN_exact (k : Kind) (q n T i : Nat) :
    rowBaseN k q (width q) n T i=rowBase k q n T i := by
  unfold rowBaseN rowBase
  rw [wireCodec_size]
  congr 1
  cases k <;> simp [tapes,outWidth] <;> congr 1 <;> omega

def HotAt (W : Bits) (base limit v : Nat) : Prop :=
  v≤limit ∧ ∀ j≤limit,
    (bitAt W (base+j) → j=v) ∧ (j=v → bitAt W (base+j))

def PairAt (W : Bits) (a v : Nat) : Prop :=
  (v=0 ∧ ¬bitAt W a ∧ ¬bitAt W (a+1)) ∨
  (v=1 ∧ ¬bitAt W a ∧ bitAt W (a+1)) ∨
  (v=2 ∧ bitAt W a ∧ ¬bitAt W (a+1))

def ShapeN (k : Kind) (q b n T i : Nat) (W : Bits) : Prop :=
  let base:=rowBaseN k q b n T i
  (∃ s,HotAt W base (q+1) s) ∧
  (∃ h,HotAt W (base+(q+2)) (n+1) h) ∧
  (∀ j<tapes k, (∃ h≤i,HotAt W (base+(q+2+(n+2)+j*(T+1))) T h) ∧
    ∀ x≤T,∃ a≤2,PairAt W (base+(q+2+(n+2)+tapes k*(T+1)+2*(j*(T+1)+x))) a) ∧
  (if k=.search then ∃ l≤i,HotAt W (base+(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1))) T l ∧
    ∀ j≤T,l≤j→¬bitAt W (base+(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+(T+1)+j))
   else True)

theorem shapeFormula_semantics (k : Kind) (q b n T i : Nat) (W : Bits) :
    Eval listModel (rowEnv q b n T i) (fun _=>W) (rawShapeFormula k) ↔ ShapeN k q b n T i W := by
  cases k <;>
    simp [rawShapeFormula,dynShape,hotExists,hotAccess,twoBitValue,Eval,evalTerm,listModel,
      rowEnv,all,existsN,free,eq,le,lt,bit,NativeFormula.and,NativeFormula.or,NativeFormula.not,
      imp,iff,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,
      dynIn,dynState,dynHead,dynCell,dynOutLen,dynOutBit,dynBase,dynRowSize,dynOutBase,dynCellBase,
      dynHeadBase,dynT,dynB,dynN,dynQ,dynK,dynRankSize,bitAt,ShapeN,HotAt,PairAt,rowBaseN,
      tapes,Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc]


def WireShape (k : Kind) (q n T i : Nat) (z : WireRow) : Prop :=
  (∃ s,HotAt z.state 0 (q+1) s) ∧
  (∃ h,HotAt z.inputHead 0 (n+1) h) ∧
  (∀ j<tapes k,
    (∃ h≤i,HotAt (z.workHeads.getD j []) 0 T h) ∧
    ∀ x≤T,∃ a≤2,PairAt ((z.workCells.getD j []).getD x []) 0 a) ∧
  (if k=.search then ∃ l≤i,HotAt z.outLength 0 T l ∧
    ∀ j≤T,l≤j→¬bitAt z.outBits j else True)

theorem hotAt_transport {w z : Bits} {base limit v : Nat}
    (h : ∀ j≤limit,w.getD (base+j) false=z.getD j false) :
    HotAt w base limit v ↔ HotAt z 0 limit v := by
  unfold HotAt bitAt
  simp only [Nat.zero_add]
  constructor <;> rintro ⟨hv,hj⟩ <;> refine ⟨hv,?_⟩
  all_goals intro j hle
  · rw [← h j hle];exact hj j hle
  · rw [h j hle];exact hj j hle

theorem pairAt_transport {w z : Bits} {base v : Nat}
    (h0 : w.getD base false=z.getD 0 false)
    (h1 : w.getD (base+1) false=z.getD 1 false) :
    PairAt w base v ↔ PairAt z 0 v := by
  unfold PairAt bitAt
  rw [h0,h1]

/-- Exact old-language shape interpretation on every geometrically packed
row, without assuming the computation is correct or that the row decodes. -/
theorem packed_shape_wire {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) {i : Nat} (hi : i≤T) :
    ShapeN k q (width q) n T i (packTrace k q n T R Z) ↔
      WireShape k q n T i (Z.getD i dummyWire) := by
  let W := packTrace k q n T R Z
  let base := rowBase k q n T i
  let z := Z.getD i dummyWire
  have hs : ∀ v,HotAt W base (q+1) v ↔ HotAt z.state 0 (q+1) v :=
    fun v=>hotAt_transport (fun j hj=>packed_state_bit hg hi hj)
  have hin : ∀ v,HotAt W (base+(q+2)) (n+1) v↔HotAt z.inputHead 0 (n+1) v := by
    intro v
    apply hotAt_transport
    intro j hj
    simpa [base,stateWidth,Nat.add_assoc] using packed_input_bit hg hi hj
  have hh : ∀ j<tapes k, ∀ v,HotAt W (base+(q+2+(n+2)+j*(T+1))) T v ↔
      HotAt (z.workHeads.getD j []) 0 T v := by
    intro j hj v
    apply hotAt_transport
    intro x hx
    simpa [base,headBase,stateWidth,inWidth,Nat.add_assoc] using packed_head_bit hg hi hj hx
  have hc : ∀ j<tapes k, ∀ x≤T, ∀ a,
    PairAt W (base+(q+2+(n+2)+tapes k*(T+1)+2*(j*(T+1)+x))) a ↔
      PairAt ((z.workCells.getD j []).getD x []) 0 a := by
    intro j hj x hx a
    apply pairAt_transport
    · simpa [base,cellBase,headBase,stateWidth,inWidth,headWidth,Nat.add_assoc] using
        packed_cell_bit hg hi hj hx (show 0<2 by decide)
    · simpa [base,cellBase,headBase,stateWidth,inWidth,headWidth,Nat.add_assoc] using
        packed_cell_bit hg hi hj hx (show 1<2 by decide)
  have hwork : (∀ j<tapes k, (∃ h≤i,HotAt W (base+(q+2+(n+2)+j*(T+1))) T h) ∧
      ∀ x≤T,∃ a≤2,PairAt W (base+(q+2+(n+2)+tapes k*(T+1)+2*(j*(T+1)+x))) a) ↔
    (∀ j<tapes k,(∃ h≤i,HotAt (z.workHeads.getD j []) 0 T h) ∧
      ∀ x≤T,∃ a≤2,PairAt ((z.workCells.getD j []).getD x []) 0 a) := by
    constructor
    · intro h j hj
      obtain ⟨⟨x,hx,hhx⟩,hcell⟩ := h j hj
      refine ⟨⟨x,hx,(hh j hj x).mp hhx⟩,?_⟩
      intro y hy
      obtain ⟨a,ha,hca⟩ := hcell y hy
      exact ⟨a,ha,(hc j hj y hy a).mp hca⟩
    · intro h j hj
      obtain ⟨⟨x,hx,hhx⟩,hcell⟩ := h j hj
      refine ⟨⟨x,hx,(hh j hj x).mpr hhx⟩,?_⟩
      intro y hy
      obtain ⟨a,ha,hca⟩ := hcell y hy
      exact ⟨a,ha,(hc j hj y hy a).mpr hca⟩
  unfold ShapeN WireShape
  rw [rowBaseN_exact]
  change ((∃ s,HotAt W base (q+1) s) ∧ (∃ h,HotAt W (base+(q+2)) (n+1) h) ∧
    _ ∧ _) ↔ ((∃ s,HotAt z.state 0 (q+1) s) ∧ (∃ h,HotAt z.inputHead 0 (n+1) h) ∧ _ ∧ _)
  simp only [hs,hin]
  cases k with
  | decision =>
    simp only [show Kind.decision ≠ Kind.search by decide,if_false,and_true]
    constructor
    · rintro ⟨h1,h2,h3⟩;exact ⟨h1,h2,hwork.mp h3⟩
    · rintro ⟨h1,h2,h3⟩;exact ⟨h1,h2,hwork.mpr h3⟩
  | search =>
    have hout : ∀ l,HotAt W (base+(q+2+(n+2)+tapes .search*(T+1)+(2*tapes .search)*(T+1))) T l ↔
        HotAt z.outLength 0 T l := by
      intro l
      apply hotAt_transport
      intro j hj
      simpa [base,outBase,cellBase,headBase,stateWidth,inWidth,headWidth,cellWidth,tapes,Nat.add_assoc,← Nat.mul_assoc,Nat.mul_comm (T+1) 2] using
        packed_outLen_bit hg hi hj
    have hb : ∀ j≤T,bitAt W (base+(q+2+(n+2)+tapes .search*(T+1)+(2*tapes .search)*(T+1)+(T+1)+j)) ↔
      bitAt z.outBits j := by
      intro j hj
      unfold bitAt
      have he := packed_outBit_bit hg hi hj
      simpa [base,outBase,cellBase,headBase,stateWidth,inWidth,headWidth,cellWidth,tapes,Nat.add_assoc,← Nat.mul_assoc,Nat.mul_comm (T+1) 2] using he
    constructor
    · rintro ⟨h1,h2,h3,⟨l,hl,hhot,hpad⟩⟩
      exact ⟨h1,h2,hwork.mp h3,l,hl,(hout l).mp hhot,fun j hj hle htrue=>hpad j hj hle ((hb j hj).mpr htrue)⟩
    · rintro ⟨h1,h2,h3,⟨l,hl,hhot,hpad⟩⟩
      exact ⟨h1,h2,hwork.mpr h3,l,hl,(hout l).mpr hhot,fun j hj hle htrue=>hpad j hj hle ((hb j hj).mp htrue)⟩

theorem hotAt_decode {w : Bits} {m v : Nat} (hl : w.length=m+1) :
    HotAt w 0 m v ↔ decodeHot (m+1) w=some v := by
  constructor
  · rintro ⟨hv,hbits⟩
    apply row_decode_of_bits hl (by omega)
    intro j hj
    obtain ⟨h1,h2⟩ := hbits j (by omega)
    exact ⟨by simpa [bitAt] using h1,by simpa [bitAt] using h2⟩
  · intro hd
    obtain ⟨hv,he⟩ := decodeHot_exact.mp hd
    refine ⟨by omega,?_⟩
    intro j hj
    have hh := oneHot_get (n:=m+1) (i:=v) (j:=j) (by omega)
    unfold bitAt
    rw [he,Nat.zero_add,hh]
    simp

theorem pairAt_decode {w : Bits} {a : Nat} (hl : w.length=2) :
    PairAt w 0 a ↔ decodeTrit w=some a := by
  cases w with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      have he : ys=[] := by simpa using hl
      subst ys
      cases x <;> cases y <;> simp [PairAt,bitAt,decodeTrit,beValue,bitNat] <;> omega


theorem literal_shape_wire {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) {i : Nat} (hi : i≤T) :
    Eval listModel (rowEnv q (width q) n T i) (fun _=>packTrace k q n T R Z) (rawShapeFormula k) ↔
      WireShape k q n T i (Z.getD i dummyWire) :=
  (shapeFormula_semantics k q (width q) n T i _).trans (packed_shape_wire hg hi)

/-- All literal wire fields satisfying the dynamic shape formula decode
to an actual config; no semantic row is supplied as a premise. -/
theorem wireShape_decode_exists {k : Kind} {q n T i : Nat} {z : WireRow}
    (hg : (wireCodec k q n T).good z) (hs : WireShape k q n T i z) :
    ∃ c,decodeWire k q n T z=some c := by
  obtain ⟨hsl,hil,hhl,hhsize,hcl,hcsize,hol,hobl⟩ :=
    (wireCodec_good k q n T z).mp hg
  obtain ⟨⟨s,hs⟩,⟨ih,hih⟩,hw,hout⟩ := hs
  have hsd := (hotAt_decode hsl).mp hs
  have hid := (hotAt_decode hil).mp hih
  have hhdec : ∀ w∈z.workHeads,∃ h,decodeHot (T+1) w=some h := by
    intro w hw'
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hw'
    have hj' : j<z.workHeads.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hj;exact h
    obtain ⟨⟨h,_,hhot⟩,_⟩ := hw j (by omega)
    have he : z.workHeads.getD j []=w := by simp [List.getD_eq_getElem?_getD,hj]
    rw [he] at hhot
    exact ⟨h,(hotAt_decode (hhsize w hw')).mp hhot⟩
  obtain ⟨heads,hheads⟩ := decodeList_exists (decodeHot (T+1)) z.workHeads hhdec
  have hhcount : heads.length=tapes k := (decodeList_length hheads).symm.trans hhl
  have hcdec : ∀ xs∈z.workCells,∃ vs,decodeList decodeTrit xs=some vs := by
    intro xs hxs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hxs
    have hj' : j<z.workCells.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hj;exact h
    have he : z.workCells.getD j []=xs := by simp [List.getD_eq_getElem?_getD,hj]
    have hx := (hw j (by omega)).2
    rw [he] at hx
    apply decodeList_exists
    intro a ha
    obtain ⟨x,hx'⟩ := List.mem_iff_getElem?.mp ha
    have hxl : x<xs.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hx';exact h
    have hxslen := (hcsize xs hxs).1
    obtain ⟨v,_,hp⟩ := hx x (by omega)
    have hev : xs.getD x []=a := by simp [List.getD_eq_getElem?_getD,hx']
    rw [hev] at hp
    exact ⟨v,(pairAt_decode ((hcsize xs hxs).2 a ha)).mp hp⟩
  obtain ⟨cells,hcells⟩ := decodeList_exists (decodeList decodeTrit) z.workCells hcdec
  have hccount : cells.length=tapes k := (decodeList_length hcells).symm.trans hcl
  have hall : cells.all (fun xs=>xs.length==T+1)=true := by
    apply List.all_eq_true.mpr
    intro vs hvs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hvs
    have hj' : j<cells.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hj;exact h
    have hdec := decodeList_nth hcells [] [] (show j<z.workCells.length by omega)
    have he : cells.getD j []=vs := by simp [List.getD_eq_getElem?_getD,hj]
    rw [he] at hdec
    have hlen := (hcsize (z.workCells.getD j []) (getD_mem (show j<z.workCells.length by omega))).1
    have hlen' := (decodeList_length hdec).symm.trans hlen
    simp [hlen']
  have hall' : ∀ xs∈cells,xs.length=T+1 := by
    intro xs hx
    simpa using (List.all_eq_true.mp hall) xs hx
  cases k with
  | decision =>
    have he : z.outLength=[] := by simpa [outWidth] using hol
    have he' : z.outBits=[] := by simpa [outWidth] using hobl
    refine ⟨⟨s,ih,heads,cells,[]⟩,?_⟩
    simp [decodeWire,hsd,hid,hheads,hcells,hhcount,hccount,he,he']
    exact hall'
  | search =>
    obtain ⟨l,_,hhot,hpad⟩ := hout
    have hlen : z.outLength.length=T+1 := by simpa [outWidth] using hol
    have hlbits : z.outBits.length=T+1 := by simpa [outWidth] using hobl
    have hld := (hotAt_decode hlen).mp hhot
    have hl : l≤T := hhot.1
    have hpad' : z.outBits=z.outBits.take l++List.replicate (T+1-l) false := by
      apply bits_eq_of_getD (by simp [hlbits,Nat.min_eq_left (by omega : l≤T+1)];omega)
      intro j hj
      have htake : (z.outBits.take l).length=l := by simp [hlbits,Nat.min_eq_left (by omega : l≤T+1)]
      by_cases hjl : j<l
      · rw [append_getD_left _ _ _ (by omega),getD_take _ _ hjl]
      · have hfalse : z.outBits.getD j false=false := by
          have hh := hpad j (by omega) (by omega)
          unfold bitAt at hh
          cases hbit : z.outBits.getD j false <;> simp_all
        rw [hfalse]
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : (z.outBits.take l).length≤j),htake]
        rw [List.getElem?_replicate]
        split <;> rfl
    refine ⟨⟨s,ih,heads,cells,z.outBits.take l⟩,?_⟩
    simp [decodeWire,hsd,hid,hheads,hcells,hhcount,hccount,hld,hlbits]
    exact ⟨hall',hpad'⟩


theorem literal_shape_decodes {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) {i : Nat} (hi : i≤T)
    (h : Eval listModel (rowEnv q (width q) n T i) (fun _=>packTrace k q n T R Z) (rawShapeFormula k)) :
    ∃ c,decodeWire k q n T (Z.getD i dummyWire)=some c :=
  wireShape_decode_exists (row_good hg dummyWire hi) ((literal_shape_wire hg hi).mp h)

/-- A complete supplied shape-valid packed table decodes to the actual
full chronological Config list. This does not assume transition correctness. -/
theorem all_literal_shapes_decode {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z))
    (h : ∀ i≤T,Eval listModel (rowEnv q (width q) n T i)
      (fun _=>packTrace k q n T R Z) (rawShapeFormula k)) :
    ∃ cs,decodeList (decodeWire k q n T) Z=some cs := by
  apply decodeList_exists
  intro z hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hz
  have hi' : i<Z.length := by obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp hi; exact hh
  have hlen := ((listCodec_good (wireCodec k q n T) (T+1) Z).mp hg.2).1
  have he : Z.getD i dummyWire=z := by simp [List.getD_eq_getElem?_getD,hi]
  have hit : i≤T := by omega
  obtain ⟨c,hc⟩ := literal_shape_decodes hg hit (h i hit)
  rw [he] at hc
  exact ⟨c,hc⟩

#print axioms append_getD_left
#print axioms append_getD_right
#print axioms wireEncode_layout
#print axioms packed_row_bit
#print axioms row_good
#print axioms wire_state_bit
#print axioms wire_input_bit
#print axioms headCodec_good
#print axioms cellCodec_good
#print axioms headPart_length
#print axioms cellPart_length
#print axioms wire_head_bit
#print axioms wire_cell_bit
#print axioms wire_outLen_bit
#print axioms wire_outBit_bit
#print axioms rowState_bound
#print axioms rowInput_bound
#print axioms rowHead_bound
#print axioms rowCell_bound
#print axioms rowOutLen_bound
#print axioms rowOutBit_bound
#print axioms packed_state_bit
#print axioms packed_input_bit
#print axioms packed_head_bit
#print axioms packed_cell_bit
#print axioms packed_outLen_bit
#print axioms packed_outBit_bit
#print axioms rowBaseN_exact
#print axioms shapeFormula_semantics
#print axioms hotAt_transport
#print axioms pairAt_transport
#print axioms packed_shape_wire
#print axioms hotAt_decode
#print axioms pairAt_decode
#print axioms literal_shape_wire
#print axioms wireShape_decode_exists
#print axioms literal_shape_decodes

#print axioms all_literal_shapes_decode

end PaperI.DynamicProof


