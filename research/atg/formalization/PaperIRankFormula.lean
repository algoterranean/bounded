import PaperINativeFormula

/-!
Literal rank increment and complete static native machine validation.
No variable exponent, binary decoding primitive, arbitrary truth oracle,
or new nonlogical symbol occurs in the bounded formulas below.
-/
namespace PaperI.RankFormula
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula

inductive BinaryInc : Bits → Bits → Prop where
  | pivot (r : Nat) :
      BinaryInc (false :: List.replicate r true) (true :: List.replicate r false)
  | keep (a : Bool) {xs ys : Bits} :
      BinaryInc xs ys → BinaryInc (a::xs) (a::ys)

theorem value_false (r : Nat) : beValue (List.replicate r false)=0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,beValue,bitNat,ih]

theorem value_true (r : Nat) : beValue (List.replicate r true)+1=2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [List.replicate_succ,beValue,bitNat,Nat.pow_succ]
    omega

theorem inc_lengths {xs ys : Bits} (h : BinaryInc xs ys) : xs.length=ys.length := by
  induction h with
  | pivot r => simp
  | keep a h ih => simp [ih]

theorem inc_values {xs ys : Bits} (h : BinaryInc xs ys) : beValue ys=beValue xs+1 := by
  induction h with
  | pivot r =>
    simpa [beValue,bitNat,value_false] using (value_true r).symm
  | @keep a xs ys h ih =>
    have hl := inc_lengths h
    simp only [beValue,ih,hl,Nat.add_assoc]

/-- Incrementing one explicit binary row is equivalent to changing
one zero pivot to one, lower ones to zeros, and preserving the prefix. -/
theorem inc_of_values {xs ys : Bits} (hl : xs.length=ys.length)
    (hv : beValue ys=beValue xs+1) : BinaryInc xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [beValue] at hl hv
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have he : xs.length=ys.length := by simpa using hl
      have ha := beValue_bound xs
      have hb := beValue_bound ys
      rw [← he] at hb
      simp only [beValue,← he] at hv
      cases a <;> cases b <;> simp [bitNat] at hv
      · exact BinaryInc.keep false (ih he hv)
      · have hmax : beValue xs+1=2^xs.length := by omega
        have hzero : beValue ys=0 := by omega
        have hx : xs=List.replicate xs.length true := by
          apply beValue_injective (by simp)
          have h := value_true xs.length
          omega
        have hy : ys=List.replicate xs.length false := by
          apply beValue_injective (by simp [he])
          rw [value_false,hzero]
        rw [hx,hy]
        exact BinaryInc.pivot _
      · omega
      · exact BinaryInc.keep true (ih he (by omega))

def PivotAt (xs ys : Bits) (p : Nat) : Prop :=
  p<xs.length ∧ xs.getD p false=false ∧ ys.getD p false=true ∧
  (∀ j<p, xs.getD j false=ys.getD j false) ∧
  (∀ j, p<j → j<xs.length → xs.getD j false=true ∧ ys.getD j false=false)

theorem inc_has_pivot {xs ys : Bits} (h : BinaryInc xs ys) :
    ∃ p, PivotAt xs ys p := by
  induction h with
  | pivot r =>
    refine ⟨0,by simp,rfl,rfl,by omega,?_⟩
    intro j hj hlen
    cases j with
    | zero => omega
    | succ j =>
      have hj' : j<r := by simpa using hlen
      simp [List.getD_eq_getElem?_getD,hj']
  | @keep a xs ys h ih =>
    obtain ⟨p,hp,h0,h1,hpre,hpost⟩ := ih
    refine ⟨p+1,by simpa using hp,h0,h1,?_,?_⟩
    · intro j hj
      cases j with
      | zero => rfl
      | succ j => exact hpre j (by omega)
    · intro j hj hlen
      cases j with
      | zero => omega
      | succ j => exact hpost j (by omega) (by simpa using hlen)

theorem replicate_of_all {xs : Bits} {a : Bool}
    (h : ∀ j<xs.length,xs.getD j false=a) :
    xs=List.replicate xs.length a := by
  apply bits_eq_of_getD (by simp)
  intro j hj
  rw [h j hj]
  simp [List.getD_eq_getElem?_getD,hj]

theorem inc_of_pivot {xs ys : Bits} (hl : xs.length=ys.length) {p : Nat}
    (h : PivotAt xs ys p) : BinaryInc xs ys := by
  induction xs generalizing ys p with
  | nil => have := h.1; simp at this
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have he : xs.length=ys.length := by simpa using hl
      obtain ⟨hp,h0,h1,hpre,hpost⟩ := h
      cases p with
      | zero =>
        have ha : a=false := h0
        have hb : b=true := h1
        subst a
        subst b
        have hx : xs=List.replicate xs.length true := replicate_of_all (fun j hj =>
          (hpost (j+1) (by omega) (by simpa using hj)).1)
        have hy : ys=List.replicate xs.length false := by
          rw [he]
          apply replicate_of_all
          intro j hj
          exact (hpost (j+1) (by omega) (by simp;omega)).2
        rw [hx,hy]
        exact BinaryInc.pivot _
      | succ p =>
        have hab : a=b := hpre 0 (by omega)
        subst b
        apply BinaryInc.keep a
        apply ih he
        refine ⟨by simpa using hp,h0,h1,?_,?_⟩
        · intro j hj
          exact hpre (j+1) (by omega)
        · intro j hj hlen
          exact hpost (j+1) (by omega) (by simpa using hlen)

theorem increment_iff_pivot {xs ys : Bits} (hl : xs.length=ys.length) :
    (∃ p,PivotAt xs ys p) ↔ beValue ys=beValue xs+1 :=
  ⟨fun ⟨_,h⟩=>inc_values (inc_of_pivot hl h),
    fun h=>inc_has_pivot (inc_of_values hl h)⟩


def rankAddr (b i j : E) : E := add (mul i b) j

/-- Free q=0,b=1; string zero has the actual rank-prefix bits.
All lower-bit carry conditions refer to already supplied rows. -/
def rankFormula : Formula :=
  let q := free 0
  let b := free 1
  let last := succ q
  let area := mul (succ last) b
  (and (le area (len 0)) (and (le one b)
    (and (all b fun j => imp (lt j b) (not (bit j 0)))
      (and (bit (rankAddr b last zero) 0)
        (all last fun i => imp (lt i last)
          (existsN b fun p => and (lt p b)
            (and (not (bit (rankAddr b i p) 0))
              (and (bit (rankAddr b (succ i) p) 0)
                (and
                  (all b fun j => imp (lt j p)
                    (iff (bit (rankAddr b i j) 0) (bit (rankAddr b (succ i) j) 0)))
                  (all b fun j => imp (and (lt p j) (lt j b))
                    (and (bit (rankAddr b i j) 0) (not (bit (rankAddr b (succ i) j) 0))))))))))))) 0

def RankLocal (q b : Nat) (w : Bits) : Prop :=
  (q+2)*b≤w.length ∧ 1≤b ∧
  (∀ j<b, ¬bitAt w j) ∧ bitAt w ((q+1)*b) ∧
  (∀ i<q+1, ∃ p<b,
    ¬bitAt w (i*b+p) ∧ bitAt w ((i+1)*b+p) ∧
    (∀ j<p, bitAt w (i*b+j) ↔ bitAt w ((i+1)*b+j)) ∧
    ∀ j, p<j → j<b → bitAt w (i*b+j) ∧ ¬bitAt w ((i+1)*b+j))

theorem rankFormula_semantics (q b : Nat) (w : Bits) :
    Eval listModel (bodyEnv q b) (fun _=>w) rankFormula ↔ RankLocal q b w := by
  simp [rankFormula,RankLocal,rankAddr,bodyEnv,listModel,bitAt,Eval,evalTerm,push,
    all,existsN,free,len,le,lt,bit,NativeFormula.and,imp,NativeFormula.not,iff,add,mul,zero,one,succ,
    Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc]
  intro _ _ _ _
  constructor
  · intro h i hi hn
    obtain ⟨p,hpb,hplt,h0,h1,hpre,hpost⟩ := h i hi hn
    refine ⟨p,hplt,h0,h1,?_,?_⟩
    · intro j hj hne
      have hh := hpre j (by omega) hj hne
      cases ha : w[i*b+j]?.getD false <;>
        cases hb : w[(i+1)*b+j]?.getD false <;> simp_all
    · intro j hj hne hjb hjbn
      exact hpost j hjb hj hne hjb hjbn
  · intro h i hi hn
    obtain ⟨p,hp,h0,h1,hpre,hpost⟩ := h i hi hn
    refine ⟨p,hp.1,hp,h0,h1,?_,?_⟩
    · intro j hjb hj hne
      rw [hpre j hj hne]
      exact ⟨id,id⟩
    · intro j hjb hj hne hjb' hjbn
      exact hpost j hj hne hjb' hjbn

def rankPrefix (q b : Nat) (w : Bits) : Option (List Bits) :=
  (listCodec (bitsCodec b) (q+2)).decode (w.take ((q+2)*b))

theorem rankPrefix_shape {q b : Nat} {w : Bits} {R : List Bits}
    (h : rankPrefix q b w=some R) :
    R.length=q+2 ∧ (∀ xs∈R,xs.length=b) ∧ (q+2)*b≤w.length := by
  obtain ⟨hg,he⟩ := ((listCodec (bitsCodec b) (q+2)).exact_decode _ _).mp h
  have hh := (listCodec_good _ _ _).mp hg
  have hs : ((listCodec (bitsCodec b) (q+2)).encode R).length=(q+2)*b := by
    rw [(listCodec (bitsCodec b) (q+2)).encode_size _ hg,listCodec_size]
    rfl
  rw [he,List.length_take] at hs
  exact ⟨hh.1,hh.2,by omega⟩

theorem rankPrefix_read {q b : Nat} {w : Bits} {R : List Bits} {i j : Nat}
    (h : rankPrefix q b w=some R) (hi : i<q+2) (hj : j<b) :
    w.getD (i*b+j) false=(R.getD i []).getD j false := by
  obtain ⟨hg,he⟩ := ((listCodec (bitsCodec b) (q+2)).exact_decode _ _).mp h
  have hh := listCodec_getD (bitsCodec b) (q+2) R hg [] hi hj
  rw [he] at hh
  have hlt : i*b+j<(q+2)*b := by
    calc
      i*b+j < i*b+b := Nat.add_lt_add_left hj _
      _ = (i+1)*b := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ (q+2)*b := Nat.mul_le_mul_right _ (by omega)
  change (w.take ((q+2)*b)).getD (i*b+j) false = _ at hh
  rw [getD_take _ _ hlt] at hh
  exact hh

theorem rankPrefix_row_length {q b : Nat} {w : Bits} {R : List Bits} {i : Nat}
    (h : rankPrefix q b w=some R) (hi : i<q+2) : (R.getD i []).length=b := by
  obtain ⟨hl,hrows,_⟩ := rankPrefix_shape h
  exact hrows _ (getD_mem (by omega : i<R.length))

theorem rankLocal_prefix {q b : Nat} {w : Bits} {R : List Bits}
    (h : rankPrefix q b w=some R) :
    RankLocal q b w ↔ RankOK q b R := by
  obtain ⟨hlen,hrows,hsize⟩ := rankPrefix_shape h
  constructor
  · rintro ⟨_,hb,hzero,htop,hstep⟩
    have hval0 : beValue (R.getD 0 [])=0 := by
      have hl0 := rankPrefix_row_length h (i:=0) (by omega)
      have hz : (R.getD 0 [])=List.replicate b false := by
        rw [← hl0]
        apply replicate_of_all
        intro j hj
        rw [hl0] at hj
        have he := rankPrefix_read h (i:=0) (j:=j) (by omega) hj
        simp only [Nat.zero_mul,Nat.zero_add] at he
        have hn := hzero j hj
        unfold bitAt at hn
        rw [he] at hn
        cases hh : (R.getD 0 []).getD j false <;> simp_all
      rw [hz,value_false]
    have hv : ∀ i, i<q+2 → beValue (R.getD i [])=i := by
      intro i
      induction i with
      | zero => exact fun _=>hval0
      | succ i ih =>
        intro hi
        obtain ⟨p,hp,hp0,hp1,hpre,hpost⟩ := hstep i (by omega)
        have hlen1 := rankPrefix_row_length h (i:=i) (by omega)
        have hlen2 := rankPrefix_row_length h (i:=i+1) hi
        have hpivot : PivotAt (R.getD i []) (R.getD (i+1) []) p := by
          refine ⟨by omega,?_,?_,?_,?_⟩
          · unfold bitAt at hp0
            rw [rankPrefix_read h (by omega : i<q+2) hp] at hp0
            cases he : (R.getD i []).getD p false <;> simp_all
          · unfold bitAt at hp1
            rw [rankPrefix_read h hi hp] at hp1
            exact hp1
          · intro j hj
            have hjb : j<b := by omega
            have hh := hpre j hj
            unfold bitAt at hh
            rw [rankPrefix_read h (by omega : i<q+2) hjb,
              rankPrefix_read h hi hjb] at hh
            cases ha : (R.getD i []).getD j false <;>
              cases hb : (R.getD (i+1) []).getD j false <;> simp_all
          · intro j hj hlen
            have hjb : j<b := by omega
            have hh := hpost j hj hjb
            unfold bitAt at hh
            rw [rankPrefix_read h (by omega : i<q+2) hjb,
              rankPrefix_read h hi hjb] at hh
            refine ⟨hh.1,?_⟩
            cases he : (R.getD (i+1) []).getD j false <;> simp_all
        have hinc := inc_values (inc_of_pivot (hlen1.trans hlen2.symm) hpivot)
        rw [ih (by omega)] at hinc
        exact hinc
    refine ⟨hlen,fun i hi=>⟨rankPrefix_row_length h hi,hv i hi⟩,?_⟩
    have hlast := rankPrefix_row_length h (i:=q+1) (by omega)
    unfold bitAt at htop
    have he := rankPrefix_read h (i:=q+1) (j:=0) (by omega) (by omega)
    simp only [Nat.add_zero] at he
    rw [he] at htop
    cases hh : R.getD (q+1) [] with
    | nil => rw [hh] at hlast; simp at hlast; omega
    | cons a as => rw [hh] at htop; simp at htop; simp [htop]
  · intro hR
    have hb : 1≤b := by rw [rank_forces_width hR]; unfold width;omega
    refine ⟨hsize,hb,?_,?_,?_⟩
    · intro j hj
      have hz : (R.getD 0 [])=List.replicate b false := by
        apply beValue_injective
        · rw [(hR.2.1 0 (by omega)).1,List.length_replicate]
        · rw [(hR.2.1 0 (by omega)).2,value_false]
      have hh := rankPrefix_read h (i:=0) (j:=j) (by omega) hj
      simp only [Nat.zero_mul,Nat.zero_add] at hh
      unfold bitAt
      rw [hh,hz]
      simp [List.getD_eq_getElem?_getD,hj]
    · have ht := hR.2.2
      have he := rankPrefix_read h (i:=q+1) (j:=0) (by omega) (by omega)
      simp only [Nat.add_zero] at he
      unfold bitAt
      rw [he]
      cases hh : R.getD (q+1) [] with
      | nil => rw [hh] at ht; contradiction
      | cons a as => rw [hh] at ht; simp at ht; simp [ht]
    · intro i hi
      have h1 := hR.2.1 i (by omega)
      have h2 := hR.2.1 (i+1) (by omega)
      have hins : BinaryInc (R.getD i []) (R.getD (i+1) []) :=
        inc_of_values (h1.1.trans h2.1.symm) (by rw [h1.2,h2.2])
      obtain ⟨p,hp,h0,h1',hpre,hpost⟩ := inc_has_pivot hins
      have hpb : p<b := by omega
      refine ⟨p,hpb,?_,?_,?_,?_⟩
      · unfold bitAt
        rw [rankPrefix_read h (by omega : i<q+2) hpb,h0]
        decide
      · unfold bitAt
        rw [rankPrefix_read h (by omega : i+1<q+2) hpb,h1']
      · intro j hj
        unfold bitAt
        rw [rankPrefix_read h (by omega : i<q+2) (by omega : j<b),
          rankPrefix_read h (by omega : i+1<q+2) (by omega : j<b),hpre j hj]
      · intro j hj hjb
        have hh := hpost j hj (by omega)
        unfold bitAt
        rw [rankPrefix_read h (by omega : i<q+2) hjb,
          rankPrefix_read h (by omega : i+1<q+2) hjb,hh.1,hh.2]
        decide

theorem rankFormula_exact (q b : Nat) (w : Bits) :
    Eval listModel (bodyEnv q b) (fun _=>w) rankFormula ↔
    ∃ R,rankPrefix q b w=some R ∧ RankOK q b R := by
  rw [rankFormula_semantics]
  constructor
  · intro h
    have hlen : (w.take ((q+2)*b)).length=(q+2)*b := by
      simp [List.length_take,Nat.min_eq_left h.1]
    obtain ⟨R,hR⟩ := fixedBits_decode_total (q+2) b _ hlen
    exact ⟨R,hR,(rankLocal_prefix hR).mp h⟩
  · rintro ⟨R,hR,hok⟩
    exact (rankLocal_prefix hR).mpr hok


/-- Whole marked code E in string 0 and the actual rank-containing word
in string 1. Free q,b. All addresses include the true unary-header offset. -/
def fullCodeFormula (k : Kind) : Formula :=
  let q:=free 0
  let b:=free 1
  let stride:=add b (numeral (2*fields k))
  let count:=mul q (numeral (scans k))
  let off:=succ q
  let area:=add off (mul count stride)
  (NativeFormula.and (le one q)
    (NativeFormula.and (eq (len 0) (succ area)) (NativeFormula.and (bit area 0)
      (NativeFormula.and (all q fun j=>imp (lt j q) (bit j 0))
        (NativeFormula.and (NativeFormula.not (bit q 0))
          (NativeFormula.and
            (all count fun r=>imp (lt r count)
              (existsN (succ q) fun z=>all b fun j=>imp (lt j b)
                (iff (bit (add off (add (mul r stride) j)) 0)
                  (bit (add (mul z b) j) 1))))
            (all count fun r=>imp (lt r count)
              (all (numeral (fields k)) fun j=>imp (lt j (numeral (fields k)))
                (let a:=add off (add (mul r stride) (add b (mul (numeral 2) j)))
                 NativeFormula.not (NativeFormula.and (bit a 0) (bit (succ a) 0))))))))))) 0

def FullCodeLocal (k : Kind) (q b : Nat) (E W : Bits) : Prop :=
  let stride:=b+2*fields k
  let count:=q*scans k
  let off:=q+1
  0<q ∧ E.length=off+count*stride+1 ∧ bitAt E (off+count*stride) ∧
  (∀ j<q,bitAt E j) ∧ ¬bitAt E q ∧
  (∀ r<count,∃ z≤q+1,∀ j<b,bitAt E (off+(r*stride+j)) ↔ bitAt W (z*b+j)) ∧
  (∀ r<count,∀ j<fields k,
    ¬(bitAt E (off+(r*stride+(b+2*j))) ∧ bitAt E (off+(r*stride+(b+2*j))+1)))

theorem fullCodeFormula_semantics (k : Kind) (q b : Nat) (E W : Bits) :
    Eval listModel (bodyEnv q b) (fun i=>if i=0 then E else W) (fullCodeFormula k) ↔
    FullCodeLocal k q b E W := by
  simp [fullCodeFormula,FullCodeLocal,bodyEnv,listModel,bitAt,Eval,evalTerm,push,
    all,existsN,free,len,eq,le,lt,bit,NativeFormula.and,imp,NativeFormula.not,iff,add,mul,one,succ,
    numeral,eval_natTerm_expanded,Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc]
  constructor
  · rintro ⟨hq,hl,hm,hpre,hzero,hdest,hact⟩
    refine ⟨by omega,hl,hm,hpre,hzero,?_,hact⟩
    intro r hr hne
    obtain ⟨z,hz,hj⟩ := hdest r hr hne
    refine ⟨z,hz,?_⟩
    intro j hj' hne'
    have hh := hj j hj' hne'
    cases hb : E[q+(1+(r*(b+2*fields k)+j))]?.getD false <;>
      cases hR : W[z*b+j]?.getD false <;> simp_all
  · rintro ⟨hq,hl,hm,hpre,hzero,hdest,hact⟩
    refine ⟨by omega,hl,hm,hpre,hzero,?_,hact⟩
    intro r hr hne
    obtain ⟨z,hz,hj⟩ := hdest r hr hne
    refine ⟨z,hz,?_⟩
    intro j hj' hne'
    rw [hj j hj' hne']
    exact ⟨id,id⟩

theorem headered_bit (q : Nat) (body : Bits) (i : Nat) :
    bitAt (mark (List.replicate q true ++ false::body)) (q+1+i) ↔
    bitAt (mark body) i := by
  have he : mark (List.replicate q true ++ false::body) =
      (List.replicate q true++[false])++mark body := by simp [mark,List.append_assoc]
  rw [he]
  unfold bitAt
  have hl : (List.replicate q true++[false]).length=q+1 := by simp
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega : (List.replicate q true++[false]).length≤q+1+i),hl]
  have hh : q+1+i-(q+1)=i := by omega
  rw [hh]

theorem headered_first (q : Nat) (body : Bits) :
    (∀ j<q,bitAt (mark (List.replicate q true++false::body)) j) ∧
    ¬bitAt (mark (List.replicate q true++false::body)) q := by
  have he : mark (List.replicate q true++false::body) =
      List.replicate q true ++ false::mark body := by simp [mark,List.append_assoc]
  constructor
  · intro j hj
    unfold bitAt
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  · unfold bitAt
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp : (List.replicate q true).length≤q)]
    simp

/-- The actual marked header is recovered from its local bounded bits.
No assumption that the input had a correctly formed header. -/
theorem recover_header {E : Bits} {q A : Nat}
    (hl : E.length=q+1+A+1) (hm : bitAt E (q+1+A))
    (hpre : ∀ j<q,bitAt E j) (hzero : ¬bitAt E q) :
    ∃ body, E=mark (List.replicate q true++false::body) ∧ body.length=A := by
  obtain ⟨raw,he,hr⟩ := marker_split hl hm
  have ht : (raw.take q).length=q := by simp [List.length_take,hr,Nat.min_eq_left (by omega : q≤q+1+A)]
  have hprefix : raw.take q=List.replicate q true := by
    have hh : ∀ j<(raw.take q).length,(raw.take q).getD j false=true := by
      intro j hj
      rw [ht] at hj
      rw [getD_take _ _ hj]
      have hv := hpre j hj
      unfold bitAt at hv
      rw [he,mark_getD_data (by omega : j<raw.length)] at hv
      exact hv
    simpa [ht] using replicate_of_all hh
  have hdrop : (raw.drop q).length=A+1 := by simp [List.length_drop,hr];omega
  cases hd : raw.drop q with
  | nil => rw [hd] at hdrop; simp at hdrop
  | cons a body =>
    have ha : a=false := by
      have hh : raw.getD q false=a := by
        have hv : (raw.drop q).getD 0 false=raw.getD q false := by
          simp [List.getD_eq_getElem?_getD,List.getElem?_drop]
        rw [hd] at hv
        exact hv.symm
      unfold bitAt at hzero
      rw [he,mark_getD_data (by omega : q<raw.length),hh] at hzero
      cases a <;> simp_all
    subst a
    have hsplit : raw=List.replicate q true++false::body := by
      rw [← List.take_append_drop q raw,hprefix,hd]
    refine ⟨body,he.trans (congrArg mark hsplit),?_⟩
    rw [hd] at hdrop
    simp at hdrop
    omega

/-- The general packed-rank prefix has exactly the same rank bit accesses
as its isolated word, for all legal rank-row indices. -/
theorem rankPrefix_same_bits {q b : Nat} {W : Bits} {R : List Bits}
    (h : rankPrefix q b W=some R) (hR : RankOK q b R)
    {z j : Nat} (hz : z≤q+1) (hj : j<b) :
    bitAt W (z*b+j)↔bitAt (rankWord q b R) (z*b+j) := by
  unfold bitAt
  rw [rankPrefix_read h (by omega : z<q+2) hj,rankWord_bit hR hz hj]

/-- FullCodeLocal is precisely a legitimate actual header followed by the
previous body check, with the rank bits read directly out of the packed word. -/
theorem fullLocal_body {k : Kind} {q b : Nat} {E W : Bits} {R : List Bits}
    (hp : rankPrefix q b W=some R) (hR : RankOK q b R) :
    FullCodeLocal k q b E W ↔
    0<q ∧ ∃ body,E=mark (List.replicate q true++false::body) ∧
      BodyLocal k q b (mark body) (rankWord q b R) := by
  constructor
  · rintro ⟨hq,hl,hm,hpre,hzero,hdest,hact⟩
    obtain ⟨body,he,hbl⟩ := recover_header hl hm hpre hzero
    refine ⟨hq,body,he,?_⟩
    rw [he] at hm hdest hact
    refine ⟨by simp [mark,hbl],(headered_bit q body _).mp hm,?_,?_⟩
    · intro r hr
      obtain ⟨z,hz,hj⟩ := hdest r hr
      refine ⟨z,hz,?_⟩
      intro j hj'
      exact (headered_bit q body _).symm.trans ((hj j hj').trans (rankPrefix_same_bits hp hR hz hj'))
    · intro r hr j hj ⟨h1,h2⟩
      exact hact r hr j hj ⟨(headered_bit q body _).mpr h1,by
        have hh := (headered_bit q body _).mpr h2
        simpa only [Nat.add_assoc] using hh⟩
  · rintro ⟨hq,body,rfl,hbl,hm,hdest,hact⟩
    have h := headered_first q body
    refine ⟨hq,?_,(headered_bit q body _).mpr hm,h.1,h.2,?_,?_⟩
    · simp [mark] at hbl ⊢
      omega
    · intro r hr
      obtain ⟨z,hz,hj⟩ := hdest r hr
      refine ⟨z,hz,?_⟩
      intro j hj'
      exact (headered_bit q body _).trans ((hj j hj').trans (rankPrefix_same_bits hp hR hz hj').symm)
    · intro r hr j hj ⟨h1,h2⟩
      exact hact r hr j hj ⟨(headered_bit q body _).mp h1,(headered_bit q body _).mp (by simpa only [Nat.add_assoc] using h2)⟩


theorem parsed_header_q {k : Kind} {E body : Bits} {C : Code} {q : Nat}
    (he : E=mark (List.replicate q true++false::body))
    (hp : parseMarked k E=some C) : C.q=q := by
  obtain ⟨body',he',_,_,_,_⟩ := parseMarked_exact hp
  have hh1 : (unmark E).bind header=some (q,body) := by rw [he];simp [unmark_mark,header_write]
  have hh2 : (unmark E).bind header=some (C.q,body') := by rw [he'];simp [unmark_mark,header_write]
  rw [hh1] at hh2
  exact (Prod.mk.inj (Option.some.inj hh2)).1.symm

theorem fullCodeFormula_parser {k : Kind} {q b : Nat} {E W : Bits} {R : List Bits}
    (hp : rankPrefix q b W=some R) (hR : RankOK q b R) :
    Eval listModel (bodyEnv q b) (fun i=>if i=0 then E else W) (fullCodeFormula k) ↔
    ∃ C,parseMarked k E=some C ∧ C.q=q := by
  rw [fullCodeFormula_semantics,fullLocal_body hp hR]
  constructor
  · rintro ⟨hq,body,he,hbody⟩
    have hparse := (bodyFormula_parser hR hq).mp ((bodyFormula_semantics _ _ _ _ _).mpr hbody)
    rw [← he] at hparse
    cases hC : parseMarked k E with
    | none => simp [hC] at hparse
    | some C => exact ⟨C,rfl,parsed_header_q he hC⟩
  · rintro ⟨C,hC,rfl⟩
    obtain ⟨body,he,hq,_,_,_⟩ := parseMarked_exact hC
    refine ⟨hq,body,he,?_⟩
    apply (bodyFormula_semantics _ _ _ _ _).mp
    apply (bodyFormula_parser hR hq).mpr
    rw [← he,hC]
    rfl

/-- Rename only string variables; number binders and all actual numeric
addresses remain unchanged. This is capture-free because bounded formulas
have no string binders. -/
def renameSterm (f : Nat→Nat) : NTerm→NTerm
  | .var i => .var i
  | .zero => .zero
  | .one => .one
  | .add a b => .add (renameSterm f a) (renameSterm f b)
  | .mul a b => .mul (renameSterm f a) (renameSterm f b)
  | .length i => .length (f i)

def renameSformula (f : Nat→Nat) : Formula→Formula
  | .falsum => .falsum
  | .truth => .truth
  | .eq a b => .eq (renameSterm f a) (renameSterm f b)
  | .strEq i j => .strEq (f i) (f j)
  | .le a b => .le (renameSterm f a) (renameSterm f b)
  | .bit a i => .bit (renameSterm f a) (f i)
  | .not p => .not (renameSformula f p)
  | .and p q => .and (renameSformula f p) (renameSformula f q)
  | .or p q => .or (renameSformula f p) (renameSformula f q)
  | .implies p q => .implies (renameSformula f p) (renameSformula f q)
  | .allLE t p => .allLE (renameSterm f t) (renameSformula f p)
  | .someLE t p => .someLE (renameSterm f t) (renameSformula f p)

theorem renameSterm_eval (M : Model) (f : Nat→Nat) (t : NTerm)
    (n : NEnv M) (s : SEnv M) :
    evalTerm M n s (renameSterm f t)=evalTerm M n (s∘f) t := by
  induction t <;> simp_all [renameSterm,evalTerm,Function.comp_def]

theorem renameSformula_eval (M : Model) (f : Nat→Nat) (p : Formula) :
    ∀ (n : NEnv M) (s : SEnv M),
    Eval M n s (renameSformula f p) ↔ Eval M n (s∘f) p := by
  induction p <;> intros <;> simp_all [renameSformula,Eval,renameSterm_eval,Function.comp_def]

/-- One actual old-language static formula. E is the whole marked native
machine code, W is the actual packed witness containing its rank prefix.
No separate decoded rank word appears among the parameters. -/
def staticFormula (k : Kind) : Formula :=
  .and (renameSformula (fun _=>1) rankFormula) (fullCodeFormula k)

theorem staticFormula_exact (k : Kind) (q b : Nat) (E W : Bits) :
    Eval listModel (bodyEnv q b) (fun i=>if i=0 then E else W) (staticFormula k) ↔
    ∃ C R, parseMarked k E=some C ∧ C.q=q ∧ rankPrefix q b W=some R ∧ RankOK q b R := by
  unfold staticFormula
  simp only [Eval,renameSformula_eval]
  change (Eval listModel (bodyEnv q b) (fun _=>W) rankFormula ∧
    Eval listModel (bodyEnv q b) (fun i=>if i=0 then E else W) (fullCodeFormula k)) ↔ _
  rw [rankFormula_exact]
  constructor
  · rintro ⟨⟨R,hp,hR⟩,hc⟩
    obtain ⟨C,hC,hq⟩ := (fullCodeFormula_parser hp hR).mp hc
    exact ⟨C,R,hC,hq,hp,hR⟩
  · rintro ⟨C,R,hC,hq,hp,hR⟩
    exact ⟨⟨R,hp,hR⟩,(fullCodeFormula_parser hp hR).mpr ⟨C,hC,hq⟩⟩

theorem rankFormula_scoped : formulaScoped 2 1 rankFormula := by
  simp [rankFormula,formulaScoped,termScoped,rankAddr,all,existsN,free,len,le,lt,bit,
    NativeFormula.and,imp,NativeFormula.not,iff,add,mul,zero,one,succ]

theorem fullCodeFormula_scoped (k : Kind) : formulaScoped 2 2 (fullCodeFormula k) := by
  simp [fullCodeFormula,formulaScoped,termScoped,all,existsN,free,len,eq,le,lt,bit,
    NativeFormula.and,imp,NativeFormula.not,iff,add,mul,one,succ,numeral,natTerm_scoped]

theorem staticFormula_scoped (k : Kind) : formulaScoped 2 2 (staticFormula k) := by
  constructor
  · simp [rankFormula,renameSformula,renameSterm,formulaScoped,termScoped,rankAddr,
      all,existsN,free,len,le,lt,bit,NativeFormula.and,imp,NativeFormula.not,iff,add,mul,zero,one,succ]
  · exact fullCodeFormula_scoped k


/-! A literal dynamic checker skeleton in the same old-language grammar.
The static formula above is fully linked to the concrete checker. Here
move relations and field offsets are proved separately; the full dynamic
formula is supplied as actual syntax, but its equivalence to checkPackedTrace
is an explicit remaining obligation. -/

def sameBit (a b : E) (s : Nat) : P := iff (bit a s) (bit b s)

def twoBitValue (a v : E) (s : Nat) : P :=
  or (NativeFormula.and (eq v zero)
      (NativeFormula.and (NativeFormula.not (bit a s)) (NativeFormula.not (bit (succ a) s))))
    (or (NativeFormula.and (eq v one)
      (NativeFormula.and (NativeFormula.not (bit a s)) (bit (succ a) s)))
      (NativeFormula.and (eq v (numeral 2))
        (NativeFormula.and (bit a s) (NativeFormula.not (bit (succ a) s)))))

def leftMove (old new : E) : P :=
  or (NativeFormula.and (eq old zero) (eq new zero)) (eq old (succ new))

def moveRelation (old new act : E) : P :=
  or (NativeFormula.and (eq act zero) (leftMove old new))
    (or (NativeFormula.and (eq act one) (eq old new))
      (NativeFormula.and (eq act (numeral 2)) (eq new (succ old))))

def inputMoveRelation (old new act limit : E) : P :=
  or (NativeFormula.and (eq act zero) (leftMove old new))
    (or (NativeFormula.and (eq act one) (eq old new))
      (NativeFormula.and (eq act (numeral 2))
        (or (NativeFormula.and (eq old limit) (eq new old))
          (NativeFormula.and (lt old limit) (eq new (succ old))))))

def moveFormula := moveRelation (free 0) (free 1) (free 2) 0
def inputMoveFormula := inputMoveRelation (free 0) (free 1) (free 2) (free 3) 0

def moveEnv (a b c l : Nat) : NEnv listModel :=
  fun i=>if i=0 then a else if i=1 then b else if i=2 then c else l

theorem moveFormula_exact (old new act : Nat) (ha : act<3) :
    Eval listModel (moveEnv old new act 0) (fun _=>[]) moveFormula ↔
    new=moveHead old act := by
  simp [moveFormula,moveRelation,leftMove,moveEnv,Eval,evalTerm,listModel,free,eq,zero,one,succ,
    add,NativeFormula.and,NativeFormula.or,numeral,eval_natTerm_expanded,moveHead]
  omega

theorem inputMoveFormula_exact (old new act n : Nat) (ha : act<3) (ho : old≤n+1) :
    Eval listModel (moveEnv old new act (n+1)) (fun _=>[]) inputMoveFormula ↔
    new=moveInput n old act := by
  simp [inputMoveFormula,inputMoveRelation,leftMove,moveEnv,Eval,evalTerm,listModel,free,eq,zero,one,succ,
    add,NativeFormula.and,NativeFormula.or,lt,numeral,eval_natTerm_expanded,moveInput,moveHead]
  omega

def hotAccess (base max v : E) : P :=
  NativeFormula.and (le v max)
    (all max fun j=>iff (bit (add base j) 1) (eq j v))

def hotExists (base max : E) : P := existsN max fun v=>hotAccess base max v

/-- Parameters: q,b,n,T. W is string 1, actual code is string 0,
actual marked input is string 2. Each address is the packed layout
from PaperI.Native.wireCodec_size, not a new invented record. -/
def dynQ := free 0
def dynB := free 1
def dynN := free 2
def dynT := free 3
def dynK (k : Kind) := numeral (tapes k)
def dynFields (k : Kind) := numeral (fields k)
def dynRankSize := mul (add dynQ (numeral 2)) dynB
def dynHeadBase := add (add dynQ (numeral 2)) (add dynN (numeral 2))
def dynCellBase (k : Kind) := add dynHeadBase (mul (dynK k) (succ dynT))
def dynOutBase (k : Kind) := add (dynCellBase k) (mul (numeral (2*tapes k)) (succ dynT))
def dynRowSize (k : Kind) := add (dynOutBase k)
  (if k=.search then mul (numeral 2) (succ dynT) else zero)
def dynBase (k : Kind) (i : E) := add dynRankSize (mul i (dynRowSize k))
def dynState (k : Kind) (i s : E) := add (dynBase k i) s
def dynIn (k : Kind) (i h : E) := add (dynBase k i) (add (add dynQ (numeral 2)) h)
def dynHead (k : Kind) (i j h : E) := add (dynBase k i) (add dynHeadBase (add (mul j (succ dynT)) h))
def dynCell (k : Kind) (i j x : E) := add (dynBase k i) (add (dynCellBase k)
    (mul (numeral 2) (add (mul j (succ dynT)) x)))
def dynOutLen (k : Kind) (i l : E) := add (dynBase k i) (add (dynOutBase k) l)
def dynOutBit (k : Kind) (i j : E) := add (dynBase k i) (add (dynOutBase k) (add (succ dynT) j))
def dynCodeRow (k : Kind) (r : E) := add (succ dynQ) (mul r (add dynB (numeral (2*fields k))))
def dynAction (k : Kind) (r j : E) := add (dynCodeRow k r) (add dynB (mul (numeral 2) j))

def dynShape (k : Kind) (i : E) : P :=
  NativeFormula.and (hotExists (dynState k i zero) (succ dynQ))
    (NativeFormula.and (hotExists (dynIn k i zero) (succ dynN))
      (NativeFormula.and
        (all (dynK k) fun j=>imp (lt j (dynK k))
          (NativeFormula.and (existsN i fun h=>hotAccess (dynHead k i j zero) dynT h)
            (all dynT fun x=> existsN (numeral 2) fun a=>twoBitValue (dynCell k i j x) a 1)))
        (if k=.search then
          existsN i fun l=>NativeFormula.and (hotAccess (dynOutLen k i zero) dynT l)
            (all dynT fun j=>imp (le l j) (NativeFormula.not (bit (dynOutBit k i j) 1)))
          else fun _=>.truth)))

def dynInitial (k : Kind) : P :=
  NativeFormula.and (bit (dynState k zero zero) 1)
    (NativeFormula.and (bit (dynIn k zero zero) 1)
      (NativeFormula.and
        (all (dynK k) fun j=>imp (lt j (dynK k))
          (NativeFormula.and (bit (dynHead k zero j zero) 1)
            (all dynT fun x=>twoBitValue (dynCell k zero j x) zero 1)))
        (if k=.search then bit (dynOutLen k zero zero) 1 else fun _=>.truth)))

def dynInputSymbol (h a : E) : P :=
  or (NativeFormula.and (eq h zero) (eq a zero))
    (or (NativeFormula.and (eq h (succ dynN)) (eq a (numeral 3)))
      (existsN dynN fun j=>NativeFormula.and (lt j dynN)
        (NativeFormula.and (eq h (succ j))
          (or (NativeFormula.and (NativeFormula.not (bit j 2)) (eq a one))
              (NativeFormula.and (bit j 2) (eq a (numeral 2)))))))

/-- Exactly K bounded number quantifiers, K a fixed native tape count. -/
def withDigits : Nat → (List E→P) → P
  | 0, p => p []
  | m+1,p => existsN (numeral 2) fun a=>withDigits m (fun rest=>p (a::rest))

def fixedConj : List P → P
  | [] => fun _=>.truth
  | p::ps => NativeFormula.and p (fixedConj ps)

def dynScanRow (k : Kind) (state insym : E) (work : List E) : E :=
  add (mul state (numeral (scans k))) (work.foldl (fun n a=>add (mul (numeral 3) n) a) insym)

def dynReadWork (k : Kind) (i : E) (work : List E) : P :=
  fixedConj ((List.range (tapes k)).map fun j=>
    existsN dynT fun h=>NativeFormula.and (bit (dynHead k i (numeral j) h) 1)
      (twoBitValue (dynCell k i (numeral j) h) (work.getD j zero) 1))

def dynNextState (k : Kind) (i r : E) : P :=
  existsN (succ dynQ) fun s=>NativeFormula.and (bit (dynState k (succ i) s) 1)
    (all dynB fun j=>imp (lt j dynB)
      (iff (bit (add (dynCodeRow k r) j) 0) (bit (rankAddr dynB s j) 1)))

def dynNextInput (k : Kind) (i r old : E) : P :=
  existsN (numeral 2) fun a=>NativeFormula.and (twoBitValue (dynAction k r (dynK k)) a 0)
    (existsN (succ dynN) fun new=>NativeFormula.and (bit (dynIn k (succ i) new) 1)
      (inputMoveRelation old new a (succ dynN)))

def dynNextWork (k : Kind) (i r : E) : P :=
  all (dynK k) fun j=>imp (lt j (dynK k))
    (existsN dynT fun old=>NativeFormula.and (bit (dynHead k i j old) 1)
      (existsN dynT fun new=>NativeFormula.and (bit (dynHead k (succ i) j new) 1)
        (existsN (numeral 2) fun wr=>NativeFormula.and (twoBitValue (dynAction k r j) wr 0)
          (existsN (numeral 2) fun mv=>NativeFormula.and (twoBitValue (dynAction k r (add (succ (dynK k)) j)) mv 0)
            (NativeFormula.and (moveRelation old new mv)
              (all dynT fun x=>NativeFormula.and
                (imp (eq x old) (twoBitValue (dynCell k (succ i) j x) wr 1))
                (imp (NativeFormula.not (eq x old))
                  (NativeFormula.and (sameBit (dynCell k i j x) (dynCell k (succ i) j x) 1)
                    (sameBit (succ (dynCell k i j x)) (succ (dynCell k (succ i) j x)) 1)))))))))

def dynNextOutput (k : Kind) (i r : E) : P :=
  if k=.decision then fun _=>.truth else
    existsN dynT fun old=>NativeFormula.and (bit (dynOutLen k i old) 1)
      (existsN dynT fun new=>NativeFormula.and (bit (dynOutLen k (succ i) new) 1)
        (existsN (numeral 2) fun act=>NativeFormula.and (twoBitValue (dynAction k r (numeral 5)) act 0)
          (NativeFormula.and
            (or (NativeFormula.and (eq act zero) (eq new old))
              (NativeFormula.and (NativeFormula.not (eq act zero))
                (NativeFormula.and (eq new (succ old))
                  (iff (bit (dynOutBit k (succ i) old) 1) (eq act (numeral 2))))))
            (all dynT fun j=>imp (lt j old) (sameBit (dynOutBit k i j) (dynOutBit k (succ i) j) 1)))))

def dynLiveStep (k : Kind) (i state : E) : P :=
  existsN (succ dynN) fun h=>NativeFormula.and (bit (dynIn k i h) 1)
    (existsN (numeral 3) fun insym=>NativeFormula.and (dynInputSymbol h insym)
      (withDigits (tapes k) fun work=>
        let r:=dynScanRow k state insym work
        NativeFormula.and (dynReadWork k i work)
          (NativeFormula.and (dynNextState k i r)
            (NativeFormula.and (dynNextInput k i r h)
              (NativeFormula.and (dynNextWork k i r) (dynNextOutput k i r))))))

def dynStep (k : Kind) (i : E) : P :=
  existsN (succ dynQ) fun s=>NativeFormula.and (bit (dynState k i s) 1)
    (NativeFormula.and
      (imp (lt s dynQ) (dynLiveStep k i s))
      (imp (le dynQ s)
        (all (dynRowSize k) fun j=>imp (lt j (dynRowSize k))
          (sameBit (add (dynBase k i) j) (add (dynBase k (succ i)) j) 1))))

def dynamicBodyFormula (k : Kind) : Formula :=
  let area:=add dynRankSize (mul (succ dynT) (dynRowSize k))
  (NativeFormula.and (eq (len 2) (succ dynN))
    (NativeFormula.and (bit dynN 2)
      (NativeFormula.and (eq (len 1) (succ area))
        (NativeFormula.and (bit area 1)
          (NativeFormula.and (dynInitial k)
            (NativeFormula.and (all dynT (dynShape k))
              (all dynT fun i=>imp (lt i dynT) (dynStep k i)))))))) 0

def validNativeTraceFormula (k : Kind) : Formula :=
  .and (staticFormula k) (dynamicBodyFormula k)


def dynamicEnv (q b n T : Nat) : NEnv listModel := fun j =>
  if j=0 then q else if j=1 then b else if j=2 then n else T

theorem dynRowSize_exact (k : Kind) (q b n T : Nat) (w : SEnv listModel) :
    evalTerm listModel (dynamicEnv q b n T) w (dynRowSize k 0) =
      (wireCodec k q n T).size := by
  rw [wireCodec_size]
  cases k <;> simp [dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynQ,dynN,dynT,dynK,
    dynamicEnv,evalTerm,listModel,free,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,tapes,outWidth] <;> omega

def twoBitFormula := twoBitValue (free 0) (free 1) 0 0

theorem twoBitFormula_exact (o v : Nat) (w : Bits) :
    Eval listModel (bodyEnv o v) (fun _=>w) twoBitFormula ↔
    v<3 ∧ v=2*bitNat (w.getD o false)+bitNat (w.getD (o+1) false) := by
  simp [twoBitFormula,twoBitValue,bodyEnv,listModel,Eval,evalTerm,free,eq,zero,one,succ,add,
    NativeFormula.and,NativeFormula.or,NativeFormula.not,bit,numeral,eval_natTerm_expanded,bitNat]
  cases h0 : w[o]?.getD false <;> cases h1 : w[o+1]?.getD false <;> simp_all <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem dynamicBodyFormula_scoped (k : Kind) : formulaScoped 4 3 (dynamicBodyFormula k) := by
  cases k <;>
    simp [dynamicBodyFormula,formulaScoped,termScoped,all,existsN,free,len,eq,le,lt,bit,NativeFormula.and,
      NativeFormula.or,imp,NativeFormula.not,iff,add,mul,zero,one,succ,numeral,natTerm_scoped,
      dynShape,dynInitial,dynStep,dynLiveStep,dynReadWork,dynNextState,dynNextInput,dynNextWork,
      dynNextOutput,dynInputSymbol,dynScanRow,dynQ,dynB,dynN,dynT,dynK,dynRankSize,dynHeadBase,
      dynCellBase,dynOutBase,dynRowSize,dynBase,dynState,dynIn,dynHead,dynCell,dynOutLen,dynOutBit,
      dynCodeRow,dynAction,rankAddr,hotAccess,hotExists,twoBitValue,sameBit,moveRelation,inputMoveRelation,
      leftMove,withDigits,fixedConj,tapes,scans,fields,List.range_succ]

#print axioms value_false
#print axioms value_true
#print axioms inc_lengths
#print axioms inc_values
#print axioms inc_of_values
#print axioms inc_has_pivot
#print axioms replicate_of_all
#print axioms inc_of_pivot
#print axioms increment_iff_pivot
#print axioms rankFormula_semantics
#print axioms rankPrefix_shape
#print axioms rankPrefix_read
#print axioms rankPrefix_row_length
#print axioms rankLocal_prefix
#print axioms rankFormula_exact
#print axioms fullCodeFormula_semantics
#print axioms headered_bit
#print axioms headered_first
#print axioms recover_header
#print axioms rankPrefix_same_bits
#print axioms fullLocal_body
#print axioms parsed_header_q
#print axioms fullCodeFormula_parser
#print axioms renameSterm_eval
#print axioms renameSformula_eval
#print axioms staticFormula_exact
#print axioms rankFormula_scoped
#print axioms fullCodeFormula_scoped
#print axioms staticFormula_scoped
#print axioms moveFormula_exact
#print axioms inputMoveFormula_exact
#print axioms dynRowSize_exact
#print axioms twoBitFormula_exact
#print axioms dynamicBodyFormula_scoped

end PaperI.RankFormula





