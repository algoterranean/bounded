import PaperI
import TwoSortedSemantics

/-!
Literal old-language syntax for concrete Paper I packed witnesses.
This file uses the actual bounded number-quantifier grammar, not an
opaque semantic predicate. The small depth-based notation constructs
ordinary de Bruijn terms and formulas: only 0,1,+,*,length,bit, equality,
order, connectives, bounded number quantifiers enter the syntax.
-/
namespace PaperI.NativeFormula
open ATG.TwoSorted
open PaperI.Native

def listModel : Model where
  Num := Nat
  Str := Bits
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  length := List.length
  le := Nat.le
  bit i w := w.getD i false = true

abbrev E := Nat → NTerm
abbrev P := Nat → Formula

def free (i : Nat) : E := fun d => .var (d+i)
def zero : E := fun _ => .zero
def one : E := fun _ => .one
def add (a b : E) : E := fun d => .add (a d) (b d)
def mul (a b : E) : E := fun d => .mul (a d) (b d)
def succ (a : E) : E := add a one
def len (s : Nat) : E := fun _ => .length s
def eq (a b : E) : P := fun d => .eq (a d) (b d)
def le (a b : E) : P := fun d => .le (a d) (b d)
def lt (a b : E) : P := fun d => .and (.le (a d) (b d)) (.not (.eq (a d) (b d)))
def bit (a : E) (s : Nat) : P := fun d => .bit (a d) s
def and (a b : P) : P := fun d => .and (a d) (b d)
def or (a b : P) : P := fun d => .or (a d) (b d)
def imp (a b : P) : P := fun d => .implies (a d) (b d)
def not (a : P) : P := fun d => .not (a d)
def iff (a b : P) : P := and (imp a b) (imp b a)

/-- Binder references are constructed at their original depth and shifted
by the number of later binders. Free variables are shifted by all binders. -/
def all (b : E) (p : E→P) : P := fun d =>
  .allLE (b d) (p (fun e => .var (e-(d+1))) (d+1))
def existsN (b : E) (p : E→P) : P := fun d =>
  .someLE (b d) (p (fun e => .var (e-(d+1))) (d+1))

def rowAddr (τ i v : E) : E := add (mul i (succ τ)) v

/-- Free numeric indices 0=b,1=τ,2=d; free string 0 is the actual
packed clock rectangle plus the marker. No power term occurs. -/
def clockFormula : Formula :=
  let b := free 0
  let τ := free 1
  let d := free 2
  let area := mul (succ d) (succ τ)
  (and (eq (len 0) (succ area))
    (and (bit area 0)
      (and (le one τ)
        (and (bit (rowAddr τ zero one) 0)
          (and (bit (rowAddr τ d τ) 0)
            (and
              (all d fun i => existsN τ fun v =>
                all τ fun j => iff (bit (rowAddr τ i j) 0) (eq j v))
              (all d fun i => imp (lt i d)
                (all τ fun u => all τ fun v =>
                  imp (and (bit (rowAddr τ i u) 0) (bit (rowAddr τ (succ i) v) 0))
                    (or (and (le (mul b u) τ) (eq v (mul b u)))
                        (and (le τ (mul b u)) (eq v τ))))))))))) 0

def clockEnv (b τ d : Nat) : NEnv listModel := fun i =>
  if i=0 then b else if i=1 then τ else d

def bitAt (w : Bits) (i : Nat) : Prop := w.getD i false=true

def ClockLocal (b τ d : Nat) (w : Bits) : Prop :=
  w.length=(d+1)*(τ+1)+1 ∧ bitAt w ((d+1)*(τ+1)) ∧ 1≤τ ∧
  bitAt w 1 ∧ bitAt w (d*(τ+1)+τ) ∧
  (∀ i≤d, ∃ v≤τ, ∀ j≤τ, bitAt w (i*(τ+1)+j) ↔ j=v) ∧
  (∀ i<d, ∀ u≤τ, ∀ v≤τ,
      bitAt w (i*(τ+1)+u) → bitAt w ((i+1)*(τ+1)+v) →
      v=min τ (b*u))

theorem min_relation (τ x v : Nat) :
    ((x≤τ ∧ v=x) ∨ (τ≤x ∧ v=τ)) ↔ v=min τ x := by
  constructor
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · rw [Nat.min_eq_right h]
    · rw [Nat.min_eq_left h]
  · intro h
    by_cases he : x≤τ
    · exact Or.inl ⟨he,h.trans (Nat.min_eq_right he)⟩
    · exact Or.inr ⟨by omega,h.trans (Nat.min_eq_left (by omega))⟩

/-- Direct evaluation of the literal old-language formula has exactly
the local one-hot/transition meaning. No supplied power graph assumed. -/
theorem clockFormula_semantics (b τ d : Nat) (w : Bits) :
    Eval listModel (clockEnv b τ d) (fun _=>w) clockFormula ↔ ClockLocal b τ d w := by
  simp [clockFormula,clockEnv,ClockLocal,listModel,bitAt,
    Eval,evalTerm,push,all,existsN,rowAddr,free,len,eq,le,lt,bit,and,or,imp,iff,
    add,mul,zero,one,succ,min_relation,Nat.lt_iff_le_and_ne,and_imp]
  intro _ _ _ _ _ _
  constructor
  · intro h i hi
    obtain ⟨v,hv,hj⟩ := h i hi
    exact ⟨v,hv,fun j hj' => ⟨(hj j hj').1,(hj j hj').2⟩⟩
  · intro h i hi
    obtain ⟨v,hv,hj⟩ := h i hi
    exact ⟨v,hv,fun j hj' => ⟨(hj j hj').mp,(hj j hj').mpr⟩⟩


/-- The marker test at the final actual position is exactly the marked
word convention, independently of the preceding data. -/
theorem marker_split {w : Bits} {N : Nat}
    (hl : w.length=N+1) (hb : bitAt w N) :
    ∃ raw, w=mark raw ∧ raw.length=N := by
  have hr : w[N]? = some true := by
    have hi : N<w.length := by omega
    rw [List.getElem?_eq_getElem hi]
    unfold bitAt at hb
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hb
    simpa using hb
  have hlast : w.getLast?=some true := by
    rw [List.getLast?_eq_getElem?,hl]
    simpa using hr
  obtain ⟨raw,hr⟩ := List.getLast?_eq_some_iff.mp hlast
  refine ⟨raw,hr,?_⟩
  rw [hr] at hl
  simp at hl
  exact hl

/-- Any bit word of the exact rectangular size has a literal row
decomposition, and the existing lossless codec decodes that decomposition. -/
theorem fixedBits_decode_total (k n : Nat) (w : Bits) (hw : w.length=k*n) :
    ∃ rows, (listCodec (bitsCodec n) k).decode w=some rows := by
  induction k generalizing w with
  | zero => have he : w=[] := by simpa using hw
            subst w
            exact ⟨[],rfl⟩
  | succ k ih =>
    have ht : (w.take n).length=n := by
      rw [List.length_take,Nat.min_eq_left]
      rw [hw,Nat.succ_mul]
      omega
    have hdrop : (w.drop n).length=k*n := by
      rw [List.length_drop,hw,Nat.succ_mul]
      omega
    obtain ⟨rows,hr⟩ := ih _ hdrop
    refine ⟨w.take n::rows,?_⟩
    change ((bitsCodec n).decode (w.take n)).bind
      (fun a => ((listCodec (bitsCodec n) k).decode (w.drop n)).bind
        (fun xs=>Option.some (a::xs)))=Option.some (w.take n::rows)
    have hfirst := ((bitsCodec n).exact_decode (w.take n) (w.take n)).mpr ⟨ht,rfl⟩
    rw [hfirst]
    simp [hr]

theorem listCodec_getD {α : Type} (A : Codec α) (k : Nat) (xs : List α)
    (h : (listCodec A k).good xs) (a : α) {i j : Nat} (hi : i<k) (hj : j<A.size) :
    ((listCodec A k).encode xs).getD (i*A.size+j) false =
      (A.encode (xs.getD i a)).getD j false := by
  induction k generalizing xs i with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨hx,ht⟩ := h
      have hsize := A.encode_size x hx
      cases i with
      | zero =>
        change (A.encode x ++ (listCodec A k).encode xs).getD (0*A.size+j) false =
          (A.encode ((x::xs).getD 0 a)).getD j false
        simp only [Nat.zero_mul,Nat.zero_add,List.getD_cons_zero]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega : j<(A.encode x).length)]
      | succ i =>
        have hi' : i<k := by omega
        change (A.encode x ++ (listCodec A k).encode xs).getD ((i+1)*A.size+j) false =
          (A.encode ((x::xs).getD (i+1) a)).getD j false
        simp only [List.getD_cons_succ]
        have hle : (A.encode x).length≤(i+1)*A.size+j := by rw [hsize,Nat.add_mul]; omega
        have hoff : (i+1)*A.size+j-(A.encode x).length=i*A.size+j := by rw [hsize,Nat.add_mul]; omega
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right hle,hoff]
        simpa only [List.getD_eq_getElem?_getD] using ih xs ht hi'

theorem clock_row_bit {τ d : Nat} {rows : List Bits} {i j : Nat}
    (h : (clockCodec τ d).good rows) (hi : i≤d) (hj : j≤τ) :
    (packClock τ d rows).getD (i*(τ+1)+j) false =
      (rows.getD i []).getD j false := by
  have hsize : ((clockCodec τ d).encode rows).length=(d+1)*(τ+1) := by
    rw [(clockCodec τ d).encode_size _ h]
    simp [clockCodec,listCodec_size,bitsCodec]
  have hlt : i*(τ+1)+j<((clockCodec τ d).encode rows).length := by
    rw [hsize]
    calc
      i*(τ+1)+j < i*(τ+1)+(τ+1) := Nat.add_lt_add_left (by omega) _
      _ = (i+1)*(τ+1) := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ (d+1)*(τ+1) := Nat.mul_le_mul_right _ (by omega)
  unfold packClock mark
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hlt]
  simpa only [clockCodec,bitsCodec,List.getD_eq_getElem?_getD,id] using
    (listCodec_getD (bitsCodec (τ+1)) (d+1) rows h [] (by omega : i<d+1) (by omega : j<τ+1))

theorem row_decode_of_bits {n i : Nat} {w : Bits} (hlen : w.length=n) (hi : i<n)
    (h : ∀ j<n, w.getD j false=true ↔ j=i) : decodeHot n w=some i := by
  apply decodeHot_exact.mpr
  refine ⟨hi,?_⟩
  apply List.ext_getElem?
  intro j
  by_cases hj : j<n
  · have hget := oneHot_get (n:=n) (i:=i) hj
    have hval : w.getD j false=decide (j=i) := by
      by_cases he : j=i
      · rw [show decide (j=i)=true by simp [he]]
        exact (h j hj).mpr he
      · have hn : ¬w.getD j false=true := fun ht => he ((h j hj).mp ht)
        cases hv : w.getD j false <;> simp_all
    have hwj : j<w.length := by omega
    have hoj : j<(oneHot n i).length := by simp [oneHot_length,hj]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hwj] at hval
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hoj] at hget
    rw [List.getElem?_eq_getElem hwj,List.getElem?_eq_getElem hoj]
    simp_all
  · have hwj : w.length≤j := by omega
    have hoj : (oneHot n i).length≤j := by simp [oneHot_length]; omega
    rw [List.getElem?_eq_none hwj,List.getElem?_eq_none hoj]

theorem decodeList_exists {α β : Type} (f : α→Option β) (xs : List α)
    (h : ∀ a∈xs, ∃ b,f a=some b) : ∃ ys,decodeList f xs=some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := h a (by simp)
    obtain ⟨ys,hys⟩ := ih (fun x hx=>h x (by simp [hx]))
    exact ⟨b::ys,by simp [decodeList,hb,hys]⟩

theorem decodeList_length {α β : Type} {f : α→Option β} {xs : List α} {ys : List β}
    (h : decodeList f xs=some ys) : xs.length=ys.length := by
  induction xs generalizing ys with
  | nil => simp [decodeList] at h; subst ys; rfl
  | cons a xs ih =>
    cases ha : f a with
    | none => simp [decodeList,ha] at h
    | some b =>
      cases hb : decodeList f xs with
      | none => simp [decodeList,ha,hb] at h
      | some bs =>
        have he : b::bs=ys := by simpa [decodeList,ha,hb] using h
        subst ys
        simp [ih hb]

theorem decodeList_nth {α β : Type} {f : α→Option β} {xs : List α} {ys : List β}
    (h : decodeList f xs=some ys) (a : α) (b : β) {i : Nat} (hi : i<xs.length) :
    f (xs.getD i a)=some (ys.getD i b) := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [decodeList,hx] at h
    | some y =>
      cases ht : decodeList f xs with
      | none => simp [decodeList,hx,ht] at h
      | some ys' =>
        have he : y::ys'=ys := by simpa [decodeList,hx,ht] using h
        subst ys
        cases i with
        | zero => simpa
        | succ i => simpa using ih ht (by simpa using hi : i<xs.length)

theorem clockLocal_checker (b τ d : Nat) (w : Bits) :
    ClockLocal b τ d w ↔ checkPackedClock b τ d w=true := by
  constructor
  · intro h
    obtain ⟨hl,hm,ht,hzero,hend,hrow,hstep⟩ := h
    obtain ⟨raw,hw,hlen⟩ := marker_split hl hm
    obtain ⟨rows,hr⟩ := fixedBits_decode_total (d+1) (τ+1) raw hlen
    have hdec : (clockCodec τ d).decode raw=some rows := hr
    obtain ⟨hg,he⟩ := ((clockCodec τ d).exact_decode _ _).mp hdec
    have hpack : w=packClock τ d rows := by rw [hw,← he];rfl
    rw [hpack] at hzero hend hrow hstep ⊢
    have hrshape := (listCodec_good (bitsCodec (τ+1)) (d+1) rows).mp hg
    have hunpack : unpackClock τ d (packClock τ d rows)=some rows := by
      simp [unpackClock,packClock,unmark_mark,((clockCodec τ d).exact_decode _ _).mpr ⟨hg,rfl⟩]
    have hdecrows : ∀ row∈rows, ∃ v, decodeHot (τ+1) row=some v := by
      intro row hmem
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hmem
      have hilt : i<rows.length := by obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp hi;exact hh
      have hidx : rows.getD i []=row := by simp [List.getD_eq_getElem?_getD,hi]
      have hid : i≤d := by have := hrshape.1;omega
      obtain ⟨v,hv,hbits⟩ := hrow i hid
      refine ⟨v,row_decode_of_bits (hrshape.2 row hmem) (by omega) ?_⟩
      intro j hj
      have hbit := clock_row_bit hg hid (show j≤τ by omega)
      rw [hidx] at hbit
      unfold bitAt at hbits
      rw [← hbit]
      exact hbits j (by omega)
    obtain ⟨vals,hvals⟩ := decodeList_exists (decodeHot (τ+1)) rows hdecrows
    have hlenvals : vals.length=d+1 := (decodeList_length hvals).symm.trans hrshape.1
    have hachar : ∀ i≤d, ∀ j≤τ,
        bitAt (packClock τ d rows) (i*(τ+1)+j) ↔ j=vals.getD i 0 := by
      intro i hi j hj
      have hi' : i<rows.length := by have := hrshape.1;omega
      have hd := decodeList_nth hvals [] 0 hi'
      obtain ⟨_,hroweq⟩ := decodeHot_exact.mp hd
      unfold bitAt
      rw [clock_row_bit hg hi hj,hroweq,oneHot_get (show j<τ+1 by omega)]
      simp
    have hcert : ClockCert b τ d (fun i=>vals.getD i 0) := by
      constructor
      · have hh := (hachar 0 (by omega) 1 ht).mp (by simpa using hzero)
        exact hh.symm
      constructor
      · intro i hi
        have h1 := (decodeHot_exact.mp (decodeList_nth hvals [] 0
          (show i<rows.length by have := hrshape.1;omega))).1
        have h2 := (decodeHot_exact.mp (decodeList_nth hvals [] 0
          (show i+1<rows.length by have := hrshape.1;omega))).1
        change vals.getD (i+1) 0=min τ (b*vals.getD i 0)
        exact hstep i hi _ (by omega) _ (by omega)
          ((hachar i (by omega) _ (by omega)).mpr rfl)
          ((hachar (i+1) (by omega) _ (by omega)).mpr rfl)
      · exact ((hachar d (by omega) τ (by omega)).mp hend).symm
    simp [checkPackedClock,hunpack,hvals,(checkClockVals_exact _ _ _ _).mpr ⟨hlenvals,hcert⟩]
  · intro h
    unfold checkPackedClock at h
    cases hu : unpackClock τ d w with
    | none => simp [hu] at h
    | some rows =>
      cases hd : decodeList (decodeHot (τ+1)) rows with
      | none => simp [hu,hd] at h
      | some vals =>
        have hcheck : checkClockVals b τ d vals=true := by simpa [hu,hd] using h
        obtain ⟨hvlen,hcert⟩ := (checkClockVals_exact _ _ _ _).mp hcheck
        obtain ⟨h0,hrec,hlast⟩ := hcert
        have h0' : vals.getD 0 0=1 := h0
        have hlast' : vals.getD d 0=τ := hlast
        unfold unpackClock at hu
        cases hm : unmark w with
        | none => simp [hm] at hu
        | some raw =>
          have hr : (clockCodec τ d).decode raw=some rows := by simpa [hm] using hu
          obtain ⟨hg,he⟩ := ((clockCodec τ d).exact_decode _ _).mp hr
          have hpack : w=packClock τ d rows := (unmark_exact hm).trans (by rw [← he];rfl)
          have hrshape := (listCodec_good (bitsCodec (τ+1)) (d+1) rows).mp hg
          have hrawlen : raw.length=(d+1)*(τ+1) := by
            rw [← he,(clockCodec τ d).encode_size _ hg]
            simp [clockCodec,listCodec_size,bitsCodec]
          have hvalrange : ∀ i≤d, vals.getD i 0≤τ := by
            intro i hi
            have hidx := decodeList_nth hd [] 0 (show i<rows.length by have := hrshape.1;omega)
            have hh := (decodeHot_exact.mp hidx).1
            omega
          have ht : 1≤τ := by have := hvalrange 0 (by omega);omega
          have hachar : ∀ i≤d, ∀ j≤τ,
              bitAt w (i*(τ+1)+j) ↔ j=vals.getD i 0 := by
            intro i hi j hj
            have hidx := decodeList_nth hd [] 0 (show i<rows.length by have := hrshape.1;omega)
            obtain ⟨_,hroweq⟩ := decodeHot_exact.mp hidx
            unfold bitAt
            rw [hpack,clock_row_bit hg hi hj,hroweq,oneHot_get (show j<τ+1 by omega)]
            simp
          refine ⟨?_,?_,ht,?_,?_,?_,?_⟩
          · rw [unmark_exact hm]
            simp [mark,hrawlen]
          · unfold bitAt
            rw [unmark_exact hm,← hrawlen]
            simp [mark,List.getD_eq_getElem?_getD]
          · have hh := (hachar 0 (by omega) 1 ht).mpr h0'.symm
            simpa using hh
          · exact (hachar d (by omega) τ (by omega)).mpr hlast'.symm
          · intro i hi
            exact ⟨_,hvalrange i hi,hachar i hi⟩
          · intro i hi u hu v hv h1 h2
            have he1 := (hachar i (by omega) u hu).mp h1
            have he2 := (hachar (i+1) (by omega) v hv).mp h2
            subst u
            subst v
            exact hrec i hi

theorem clockFormula_checker (b τ d : Nat) (w : Bits) :
    Eval listModel (clockEnv b τ d) (fun _=>w) clockFormula ↔
    checkPackedClock b τ d w=true :=
  (clockFormula_semantics b τ d w).trans (clockLocal_checker b τ d w)


def natTerm : Nat → NTerm
  | 0 => .zero
  | n+1 => .add (natTerm n) .one
def numeral (n : Nat) : E := fun _ => natTerm n
theorem eval_natTerm (n : Nat) (e : NEnv listModel) (s : SEnv listModel) :
    evalTerm listModel e s (natTerm n)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.add (evalTerm listModel e s (natTerm n)) 1=n+1
    rw [ih]

theorem eval_natTerm_expanded (n : Nat) (e : Nat→Nat) (s : Nat→Bits) :
    evalTerm ({Num:=Nat,Str:=Bits,zero:=0,one:=1,add:=Nat.add,mul:=Nat.mul,length:=List.length,le:=Nat.le,bit:=fun i w=>w.getD i false=true} : Model) e s (natTerm n)=n :=
  eval_natTerm n e s

/-- Marked raw table body: free numeric variables q=0,b=1; string 0 is
the marked body, string 1 is the actual rank section at offset zero.
The destination is matched to one of the supplied q+2 rank rows,
rather than evaluated using an unavailable place-value power. -/
def bodyFormula (k : Kind) : Formula :=
  let q:=free 0
  let b:=free 1
  let stride:=add b (numeral (2*fields k))
  let count:=mul q (numeral (scans k))
  let area:=mul count stride
  (and (eq (len 0) (succ area)) (and (bit area 0)
    (and
      (all count fun r => imp (lt r count)
        (existsN (succ q) fun z => all b fun j => imp (lt j b)
          (iff (bit (add (mul r stride) j) 0) (bit (add (mul z b) j) 1))))
      (all count fun r => imp (lt r count)
        (all (numeral (fields k)) fun j => imp (lt j (numeral (fields k)))
          (let a:=add (mul r stride) (add b (mul (numeral 2) j))
           not (and (bit a 0) (bit (succ a) 0)))))))) 0

def bodyEnv (q b : Nat) : NEnv listModel := fun i => if i=0 then q else b

def BodyLocal (k : Kind) (q b : Nat) (body rank : Bits) : Prop :=
  let stride:=b+2*fields k
  let count:=q*scans k
  body.length=count*stride+1 ∧ bitAt body (count*stride) ∧
  (∀ r<count, ∃ z≤q+1, ∀ j<b,
    bitAt body (r*stride+j) ↔ bitAt rank (z*b+j)) ∧
  (∀ r<count, ∀ j<fields k,
    ¬(bitAt body (r*stride+(b+2*j)) ∧ bitAt body (r*stride+(b+2*j)+1)))

theorem bodyFormula_semantics (k : Kind) (q b : Nat) (body rank : Bits) :
    Eval listModel (bodyEnv q b) (fun i=>if i=0 then body else rank) (bodyFormula k) ↔
      BodyLocal k q b body rank := by
  simp [bodyFormula,BodyLocal,bodyEnv,listModel,bitAt,Eval,evalTerm,push,
    all,existsN,free,len,eq,lt,bit,and,imp,not,iff,add,mul,one,succ,numeral,eval_natTerm_expanded,
    Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc]
  intro _ _ _
  constructor
  · intro h r hr hne
    obtain ⟨z,hz,hj⟩ := h r hr hne
    refine ⟨z,hz,?_⟩
    intro j hj' hne'
    have hh := hj j hj' hne'
    cases hb : body[r*(b+2*fields k)+j]?.getD false <;>
      cases hR : rank[z*b+j]?.getD false <;> simp_all
  · intro h r hr hne
    obtain ⟨z,hz,hj⟩ := h r hr hne
    refine ⟨z,hz,?_⟩
    intro j hj' hne'
    rw [hj j hj' hne']
    exact ⟨id,id⟩


theorem beValue_injective {a b : Bits} (hl : a.length=b.length)
    (hv : beValue a=beValue b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have he : xs.length=ys.length := by simpa using hl
      have ha := beValue_bound xs
      have hb := beValue_bound ys
      rw [← he] at hb
      unfold beValue at hv
      rw [← he] at hv
      cases x <;> cases y <;> simp [bitNat] at hv
      · rw [ih he hv]
      · omega
      · omega
      · rw [ih he (by omega)]

theorem slice_bit (w : Bits) (o n j : Nat) (hj : j<n) :
    ((w.drop o).take n).getD j false=w.getD (o+j) false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_drop,hj]

theorem slice_length {w : Bits} {o n : Nat} (h : o+n≤w.length) :
    ((w.drop o).take n).length=n := by simp [Nat.min_eq_left (show n≤w.length-o by omega)]

theorem bits_eq_of_getD {a b : Bits} (hl : a.length=b.length)
    (h : ∀ j<a.length, a.getD j false=b.getD j false) : a=b := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<a.length
  · have hb : i<b.length := by omega
    have hh := h i hi
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb] at hh
    simp at hh
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hb,hh]
  · rw [List.getElem?_eq_none (by omega : a.length≤i),List.getElem?_eq_none (by omega : b.length≤i)]

theorem mark_getD_data {w : Bits} {i : Nat} (hi : i<w.length) :
    (mark w).getD i false=w.getD i false := by
  simp [mark,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem two_bit_legal {w : Bits} (hl : w.length=2) :
    beValue w<3 ↔ ¬(w.getD 0 false=true ∧ w.getD 1 false=true) := by
  cases w with
  | nil => simp at hl
  | cons a tail =>
    cases tail with
    | nil => simp at hl
    | cons b rest =>
      have hr : rest=[] := by simpa using hl
      subst rest
      cases a <;> cases b <;> decide

/-- Actual rank word is the very contiguous prefix used by the packed codec. -/
def rankWord (q b : Nat) (R : List Bits) : Bits :=
  (listCodec (bitsCodec b) (q+2)).encode R

theorem rankWord_good {q b : Nat} {R : List Bits} (hR : RankOK q b R) :
    (listCodec (bitsCodec b) (q+2)).good R := by
  rw [listCodec_good]
  refine ⟨hR.1,?_⟩
  intro row hr
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  have hi' : i<R.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hi;exact h
  have he : R.getD i []=row := by simp [List.getD_eq_getElem?_getD,hi]
  rw [← he]
  exact (hR.2.1 i (by have := hR.1;omega)).1

theorem rankWord_bit {q b j z : Nat} {R : List Bits} (hR : RankOK q b R)
    (hz : z≤q+1) (hj : j<b) :
    (rankWord q b R).getD (z*b+j) false=(R.getD z []).getD j false :=
  listCodec_getD (bitsCodec b) (q+2) R (rankWord_good hR) [] (by omega) hj

theorem dest_slice (k : Kind) (q : Nat) (body : Bits) (r : Nat) :
    (rowFrom k q body r).dest=beValue ((body.drop (r*rowWidth k q)).take (width q)) := by
  simp [rowFrom,List.take_take,rowWidth,Nat.min_eq_left]

theorem action_slice (k : Kind) (q : Nat) (body : Bits) (r j : Nat)
    (hj : j<fields k) :
    (rowFrom k q body r).actions.getD j 0 =
      beValue ((body.drop (r*rowWidth k q+(width q+2*j))).take 2) := by
  simp only [rowFrom,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some]
  rw [List.drop_take,List.take_take,List.drop_drop]
  have hmin : min 2 (rowWidth k q-(width q+2*j))=2 := by
    unfold rowWidth
    omega
  rw [hmin]

theorem all_actions_iff (k : Kind) (q : Nat) (body : Bits) (r : Nat) :
    (∀ a∈(rowFrom k q body r).actions,a<3) ↔
    (∀ j<fields k,(rowFrom k q body r).actions.getD j 0<3) := by
  constructor
  · intro h j hj
    exact h _ (getD_mem (by simpa [rowFrom_length] using hj))
  · intro h a ha
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ha
    have hlt : j<(rowFrom k q body r).actions.length := by obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.mp hj;exact hh
    have he : (rowFrom k q body r).actions.getD j 0=a := by simp [List.getD_eq_getElem?_getD,hj]
    rw [← he]
    exact h j (by simpa [rowFrom_length] using hlt)

/-- Body formula validates all literal native rows, conditional on the
actual supplied rank certificate independently checking. -/
theorem bodyLocal_rows (k : Kind) (q b : Nat) (body : Bits) (R : List Bits)
    (hR : RankOK q b R) :
    BodyLocal k q b (mark body) (rankWord q b R) ↔
      body.length=q*scans k*rowWidth k q ∧
      ∀ r<q*scans k, rowOK k q (rowFrom k q body r)=true := by
  have hb := rank_forces_width hR
  subst b
  let b := width q
  let s := rowWidth k q
  have hs : s=b+2*fields k := rfl
  have hsp : 0<s := by unfold s rowWidth width; omega
  have hlen_iff : (mark body).length=q*scans k*(b+2*fields k)+1 ↔
      body.length=q*scans k*s := by simp [mark,hs]
  constructor
  · rintro ⟨hlen,_,hdest,hact⟩
    have hl := hlen_iff.mp hlen
    refine ⟨hl,?_⟩
    intro r hr
    have hend : r*s+s≤body.length := by
      have hh:=Nat.mul_le_mul_right s (show r+1≤q*scans k by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega
    obtain ⟨z,hz,hbits⟩ := hdest r hr
    have hdr : ((body.drop (r*s)).take b).length=b :=
      slice_length (by omega)
    have hrlen := (hR.2.1 z (by omega)).1
    have hde : ((body.drop (r*s)).take b)=R.getD z [] := by
      apply bits_eq_of_getD (hdr.trans hrlen.symm)
      intro j hj
      have hj' : j<b := by omega
      have hh := hbits j hj'
      unfold bitAt at hh
      change (mark body).getD (r*(b+2*fields k)+j) false=true ↔
        (rankWord q b R).getD (z*b+j) false=true at hh
      rw [← hs,mark_getD_data (by omega),rankWord_bit hR hz hj'] at hh
      rw [slice_bit _ _ _ _ hj']
      cases ha : body.getD (r*s+j) false <;> cases hR' : (R.getD z []).getD j false <;> simp_all
    apply (rowOK_iff k q _).mpr
    refine ⟨?_,rowFrom_length _ _ _ _,(all_actions_iff k q body r).mpr ?_⟩
    · rw [dest_slice]
      change beValue ((body.drop (r*s)).take b)≤q+1
      rw [hde,(hR.2.1 z (by omega)).2]
      exact hz
    · intro j hj
      rw [action_slice k q body r j hj]
      change beValue ((body.drop (r*s+(b+2*j))).take 2)<3
      have hbound : r*s+(b+2*j)+2≤body.length := by omega
      apply (two_bit_legal (slice_length hbound)).mpr
      rw [slice_bit _ _ _ _ (by decide : 0<2),slice_bit _ _ _ _ (by decide : 1<2)]
      have hh := hact r hr j hj
      unfold bitAt at hh
      rw [← hs,mark_getD_data (by omega),mark_getD_data (by omega)] at hh
      simpa using hh
  · rintro ⟨hl,hrows⟩
    change body.length=q*scans k*s at hl
    refine ⟨hlen_iff.mpr hl,?_,?_,?_⟩
    · have he : q*scans k*(width q+2*fields k)=body.length := by simpa [s,rowWidth] using hl.symm
      rw [he]
      simp [bitAt,mark,List.getD_eq_getElem?_getD]
    · intro r hr
      have hend : r*s+s≤body.length := by
        have hh:=Nat.mul_le_mul_right s (show r+1≤q*scans k by omega)
        rw [Nat.add_mul,Nat.one_mul] at hh
        omega
      let z := (rowFrom k q body r).dest
      have hz : z≤q+1 := ((rowOK_iff k q _).mp (hrows r hr)).1
      refine ⟨z,hz,?_⟩
      intro j hj
      have hdr : ((body.drop (r*s)).take b).length=b := slice_length (by omega)
      have hrlen := (hR.2.1 z (by omega)).1
      have hde : ((body.drop (r*s)).take b)=R.getD z [] := by
        apply beValue_injective (hdr.trans hrlen.symm)
        rw [(hR.2.1 z (by omega)).2]
        exact (dest_slice k q body r).symm
      unfold bitAt
      rw [rankWord_bit hR hz hj]
      have hh : (mark body).getD (r*(b+2*fields k)+j) false =
          (R.getD z []).getD j false := by
        rw [← hs,mark_getD_data (by omega),← slice_bit body (r*s) b j hj,hde]
      rw [hh]
    · intro r hr j hj
      have hend : r*s+s≤body.length := by
        have hh:=Nat.mul_le_mul_right s (show r+1≤q*scans k by omega)
        rw [Nat.add_mul,Nat.one_mul] at hh
        omega
      have hlegal := (all_actions_iff k q body r).mp ((rowOK_iff k q _).mp (hrows r hr)).2.2 j hj
      rw [action_slice k q body r j hj] at hlegal
      change beValue ((body.drop (r*s+(b+2*j))).take 2)<3 at hlegal
      have hbound : r*s+(b+2*j)+2≤body.length := by omega
      have hh := (two_bit_legal (slice_length hbound)).mp hlegal
      rw [slice_bit _ _ _ _ (by decide : 0<2),slice_bit _ _ _ _ (by decide : 1<2)] at hh
      unfold bitAt
      rw [← hs,mark_getD_data (by omega),mark_getD_data (by omega)]
      simpa using hh


theorem bodyFormula_parser {k : Kind} {q b : Nat} {body : Bits} {R : List Bits}
    (hR : RankOK q b R) (hq : 0<q) :
    Eval listModel (bodyEnv q b) (fun i=>if i=0 then mark body else rankWord q b R) (bodyFormula k) ↔
    (parseMarked k (mark (List.replicate q true ++ false::body))).isSome=true := by
  rw [bodyFormula_semantics,bodyLocal_rows k q b body R hR]
  have hrows : (∀ r<q*scans k,rowOK k q (rowFrom k q body r)=true) ↔
      (bodyRows k q body).all (rowOK k q)=true := by
    rw [List.all_eq_true]
    constructor
    · intro h r hr
      obtain ⟨i,hi,he⟩ := List.mem_map.mp hr
      rw [← he]
      exact h i (List.mem_range.mp hi)
    · intro h i hi
      apply h
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  rw [hrows]
  simp [parseMarked,unmark_mark,parseRaw,header_write,hq]


/-- The expressions are truly in fixed finite two-sorted contexts: no
unintended extra free numeric or string parameter was introduced. -/
theorem clockFormula_scoped : formulaScoped 3 1 clockFormula := by
  simp [clockFormula,formulaScoped,termScoped,all,existsN,rowAddr,free,len,eq,le,lt,bit,and,or,imp,iff,
    add,mul,zero,one,succ]

theorem natTerm_scoped (k l n : Nat) : termScoped k l (natTerm n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,True.intro⟩

theorem bodyFormula_scoped (k : Kind) : formulaScoped 2 2 (bodyFormula k) := by
  simp [bodyFormula,formulaScoped,termScoped,all,existsN,free,len,eq,lt,bit,and,imp,not,iff,
    add,mul,one,succ,numeral,natTerm_scoped]

#print axioms min_relation
#print axioms clockFormula_semantics
#print axioms marker_split
#print axioms fixedBits_decode_total
#print axioms listCodec_getD
#print axioms clock_row_bit
#print axioms row_decode_of_bits
#print axioms decodeList_exists
#print axioms decodeList_length
#print axioms decodeList_nth
#print axioms clockLocal_checker
#print axioms clockFormula_checker
#print axioms eval_natTerm
#print axioms eval_natTerm_expanded
#print axioms bodyFormula_semantics
#print axioms beValue_injective
#print axioms slice_bit
#print axioms slice_length
#print axioms bits_eq_of_getD
#print axioms mark_getD_data
#print axioms two_bit_legal
#print axioms rankWord_good
#print axioms rankWord_bit
#print axioms dest_slice
#print axioms action_slice
#print axioms all_actions_iff
#print axioms bodyLocal_rows
#print axioms bodyFormula_parser
#print axioms clockFormula_scoped
#print axioms natTerm_scoped
#print axioms bodyFormula_scoped

end PaperI.NativeFormula




