import PaperIPrefixAssignment

/-! Actual bounded raw token emitter in arbitrary V0 models. Its local
sign/name-stroke/terminator coordinates are not a replacement encoding. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PaperI.PrefixTokens
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical

def MLitAt (M : Model) (name pol j code : M.Num) : Prop :=
  (j=M.zero∧((pol=M.one∧code=nv M 2)∨(pol=M.zero∧code=nv M 3)))∨
  (M.le M.one j∧M.le j (suc M name)∧code=nv M 4)∨
  (j=M.add name (nv M 2)∧code=nv M 5)

def MSegAt (M : Model) (L base start step count pol j code : M.Num) : Prop :=
  ∃ i,strict M i count∧∃ u,M.le u L∧prefixEqI M start step i u∧
    ∃ off,M.le off L∧j=M.add (M.add base u) off∧MLitAt M (M.add start (M.mul i step)) pol off code

def MRecordAt (M : Model) (j code L hn hp start step count pol a b : M.Num) : Prop :=
  ∃ u,M.le u L∧prefixEqI M start step count u∧
  let hb:=M.add M.one (M.add hn (nv M 3))
  let endb:=M.add hb u
  L=M.add (M.add (M.add endb (M.mul (nv M 3) a)) (M.mul (nv M 4) b)) M.one ∧
  (j=M.zero∧code=M.zero ∨
    (∃ off,M.le off L∧j=M.add M.one off∧MLitAt M hn hp off code) ∨
    MSegAt M L hb start step count pol j code ∨
    MSegAt M L endb M.zero M.zero a M.one j code ∨
    MSegAt M L (M.add endb (M.mul (nv M 3) a)) M.one M.zero b M.one j code ∨
    suc M j=L∧code=M.one)

theorem eval_leE (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (a b : E) :
    Eval M n s (le a b d)↔M.le (V M n s d a) (V M n s d b) := Iff.rfl
theorem eval_bitE (M : Model) (n : NEnv M) (s : SEnv M) (d i : Nat) (a : E) :
    Eval M n s (bit a i d)↔M.bit (V M n s d a) (s i) := Iff.rfl

theorem litAt_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (name pol j code : E) :
    Eval M n s (litAtRel name pol j code d)↔MLitAt M (V M n s d name) (V M n s d pol) (V M n s d j) (V M n s d code) := by
  simp only [litAtRel,MLitAt,eval_disj,eval_conj,eval_eqE,eval_leE,
    mval_zero,mval_one,mval_N,mval_plus,mval_succ]

theorem prefixRel_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (start step j u : E) :
    Eval M n s (prefixRel start step j u d)↔prefixEqI M (V M n s d start) (V M n s d step) (V M n s d j) (V M n s d u) := by
  simp only [prefixRel,prefixEqI,eval_eqE,mval_plus,mval_times,mval_N]

set_option maxHeartbeats 4000000 in
theorem segAt_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat)
    (L base start step count pol j code : E)
    (hL : Stable L d) (hbase : Stable base d) (hstart : Stable start d) (hstep : Stable step d)
    (hc : Stable count d) (hp : Stable pol d) (hj : Stable j d) (hcode : Stable code d) :
    Eval M n s (segAtRel L base start step count pol j code d)↔
      MSegAt M (V M n s d L) (V M n s d base) (V M n s d start) (V M n s d step)
        (V M n s d count) (V M n s d pol) (V M n s d j) (V M n s d code) := by
  simp only [segAtRel,MSegAt,eval_ex,eval_conj,eval_ltI,eval_eqE,prefixRel_semI,litAt_semI,
    mval_plus,mval_times,shift_stable hc,shift_stable hL,stable_vals_2 hL,
    stable_vals_2 hstart,stable_vals_2 hstep,stable_vals_3 hbase,stable_vals_3 hstart,stable_vals_3 hstep,
    stable_vals_3 hp,stable_vals_3 hj,stable_vals_3 hcode,
    stable_vals_2 (stable_boundVar d),shift_stable (stable_boundVar d),shift_stable (stable_boundVar (d+1)),val_boundVar]
  constructor
  · rintro ⟨i,_,hi,u,hu,he,off,ho,hj,hl⟩;exact ⟨i,hi,u,hu,he,off,ho,hj,hl⟩
  · rintro ⟨i,hi,u,hu,he,off,ho,hj,hl⟩;exact ⟨i,hi.1,hi,u,hu,he,off,ho,hj,hl⟩

set_option maxHeartbeats 4000000 in
theorem recordAt_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat)
    (j code L hn hp start step count pol a b : E)
    (hj : Stable j d) (hcode : Stable code d) (hL : Stable L d)
    (hhn : Stable hn d) (hhp : Stable hp d) (hstart : Stable start d) (hstep : Stable step d)
    (hc : Stable count d) (hpol : Stable pol d) (ha : Stable a d) (hb : Stable b d) :
    Eval M n s (recordAtRel j code L hn hp start step count pol a b d)↔
      MRecordAt M (V M n s d j) (V M n s d code) (V M n s d L)
      (V M n s d hn) (V M n s d hp) (V M n s d start) (V M n s d step)
      (V M n s d count) (V M n s d pol) (V M n s d a) (V M n s d b) := by
  have hL' := stable_weaken hL (by omega : d≤d+1)
  have hbase : Stable (plus one (plus hn (N 3))) (d+1) :=
    stable_plus (stable_one _) (stable_plus (stable_weaken hhn (by omega)) (stable_N _ _))
  have hend:=stable_plus hbase (stable_boundVar d)
  have hend' := stable_plus hend (stable_times (stable_N 3 (d+1)) (stable_weaken ha (by omega)))
  simp (disch := solve_by_elim [stable_weaken,stable_N,stable_zero,stable_one]) only
    [recordAtRel,MRecordAt,eval_ex,eval_conj,eval_disj,eval_eqE,prefixRel_semI,litAt_semI,segAt_semI,
     mval_plus,mval_times,mval_zero,mval_one,mval_N,mval_succ,
     shift_stable hL,shift_stable hhn,shift_stable hhp,shift_stable hstart,shift_stable hstep,
     shift_stable hc,shift_stable hpol,shift_stable ha,shift_stable hb,shift_stable hj,shift_stable hcode,
     stable_vals_2 hj,stable_vals_2 hhp,stable_vals_2 hhn,stable_vals_2 hcode,val_boundVar]
  have hS1 (i : M.Num) := segAt_semI M (push i n) s (d+1) L (plus one (plus hn (N 3))) start step count pol j code
    hL' hbase (stable_weaken hstart (by omega)) (stable_weaken hstep (by omega))
    (stable_weaken hc (by omega)) (stable_weaken hpol (by omega)) (stable_weaken hj (by omega)) (stable_weaken hcode (by omega))
  have hS2 (i : M.Num) := segAt_semI M (push i n) s (d+1) L (plus (plus one (plus hn (N 3))) (boundVar d)) zero zero a one j code
    hL' hend (stable_zero _) (stable_zero _) (stable_weaken ha (by omega)) (stable_one _)
    (stable_weaken hj (by omega)) (stable_weaken hcode (by omega))
  have hS3 (i : M.Num) := segAt_semI M (push i n) s (d+1) L (plus (plus (plus one (plus hn (N 3))) (boundVar d)) (times (N 3) a)) one zero b one j code
    hL' hend' (stable_one _) (stable_zero _) (stable_weaken hb (by omega)) (stable_one _)
    (stable_weaken hj (by omega)) (stable_weaken hcode (by omega))
  simp only [hS1,hS2,hS3,mval_plus,mval_times,mval_zero,mval_one,mval_N,val_boundVar,
    shift_stable hL,shift_stable hhn,shift_stable hstart,shift_stable hstep,shift_stable hc,shift_stable hpol,
    shift_stable ha,shift_stable hb,shift_stable hj,shift_stable hcode]


theorem stable_vals_5 {M : Model} {a : E} {d : Nat} (h : Stable a d)
    (n : NEnv M) (s : SEnv M) (i0 i1 i2 i3 i4 : M.Num) :
    V M (push i4 (push i3 (push i2 (push i1 (push i0 n))))) s (d+5) a=V M n s d a := by
  rw [shift_val h (by omega : d≤d+4),stable_vals_4 h]
theorem stable_vals_6 {M : Model} {a : E} {d : Nat} (h : Stable a d)
    (n : NEnv M) (s : SEnv M) (i0 i1 i2 i3 i4 i5 : M.Num) :
    V M (push i5 (push i4 (push i3 (push i2 (push i1 (push i0 n)))))) s (d+6) a=V M n s d a := by
  rw [shift_val h (by omega : d≤d+5),stable_vals_5 h]
theorem stable_vals_7 {M : Model} {a : E} {d : Nat} (h : Stable a d)
    (n : NEnv M) (s : SEnv M) (i0 i1 i2 i3 i4 i5 i6 : M.Num) :
    V M (push i6 (push i5 (push i4 (push i3 (push i2 (push i1 (push i0 n))))))) s (d+7) a=V M n s d a := by
  rw [shift_val h (by omega : d≤d+6),stable_vals_6 h]
theorem stable_vals_8 {M : Model} {a : E} {d : Nat} (h : Stable a d)
    (n : NEnv M) (s : SEnv M) (i0 i1 i2 i3 i4 i5 i6 i7 : M.Num) :
    V M (push i7 (push i6 (push i5 (push i4 (push i3 (push i2 (push i1 (push i0 n)))))))) s (d+8) a=V M n s d a := by
  rw [shift_val h (by omega : d≤d+7),stable_vals_7 h]


def MRowToken (M : Model) (D row L j code : M.Num) (Z : M.Str) : Prop :=
  ∃ hn,M.le hn D∧M.bit (tableAddrI M D row M.zero hn) Z∧
  ∃ hp,M.le hp D∧M.bit (tableAddrI M D row M.one hp) Z∧
  ∃ x,M.le x D∧M.bit (tableAddrI M D row (nv M 2) x) Z∧
  ∃ step,M.le step D∧M.bit (tableAddrI M D row (nv M 3) step) Z∧
  ∃ c,M.le c D∧M.bit (tableAddrI M D row (nv M 4) c) Z∧
  ∃ pol,M.le pol D∧M.bit (tableAddrI M D row (nv M 5) pol) Z∧
  ∃ a,M.le a D∧M.bit (tableAddrI M D row (nv M 6) a) Z∧
  ∃ b,M.le b D∧M.bit (tableAddrI M D row (nv M 7) b) Z∧
    MRecordAt M j code L hn hp x step c pol a b

set_option maxHeartbeats 4000000 in
theorem rowToken_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat)
    (D row L j code : E) (hD : Stable D d) (hr : Stable row d)
    (hL : Stable L d) (hj : Stable j d) (hcode : Stable code d) :
    Eval M n s (rowTokenRel D row L j code d)↔
      MRowToken M (V M n s d D) (V M n s d row) (V M n s d L) (V M n s d j) (V M n s d code) (s 0) := by
  have hrec (hn hp x step c pol a b : M.Num) :=
    recordAt_semI M (push b (push a (push pol (push c (push step (push x (push hp (push hn n)))))))) s (d+8)
      j code L (boundVar d) (boundVar (d+1)) (boundVar (d+2)) (boundVar (d+3))
      (boundVar (d+4)) (boundVar (d+5)) (boundVar (d+6)) (boundVar (d+7))
      (stable_weaken hj (by omega)) (stable_weaken hcode (by omega)) (stable_weaken hL (by omega))
      (stable_weaken (stable_boundVar d) (by omega)) (stable_weaken (stable_boundVar (d+1)) (by omega))
      (stable_weaken (stable_boundVar (d+2)) (by omega)) (stable_weaken (stable_boundVar (d+3)) (by omega))
      (stable_weaken (stable_boundVar (d+4)) (by omega)) (stable_weaken (stable_boundVar (d+5)) (by omega))
      (stable_weaken (stable_boundVar (d+6)) (by omega)) (stable_boundVar (d+7))
  simp only [rowTokenRel,withField,eval_ex,eval_conj,eval_bitE,fieldAddr,tableAddrI,MRowToken,
    mval_plus,mval_times,mval_zero,mval_one,mval_N,mval_succ,
    shift_stable hD,shift_stable hr,
    stable_vals_2 hD,stable_vals_2 hr,
    stable_vals_3 hD,stable_vals_3 hr,
    stable_vals_4 hD,stable_vals_4 hr,
    stable_vals_5 hD,stable_vals_5 hr,
    stable_vals_6 hD,stable_vals_6 hr,
    stable_vals_7 hD,stable_vals_7 hr,
    stable_vals_8 hD,stable_vals_8 hr,
    hrec,stable_vals_8 hj,stable_vals_8 hL,stable_vals_8 hcode,
    stable_vals_7 (stable_boundVar d),stable_vals_6 (stable_boundVar (d+1)),stable_vals_5 (stable_boundVar (d+2)),
    stable_vals_4 (stable_boundVar (d+3)),stable_vals_3 (stable_boundVar (d+4)),stable_vals_2 (stable_boundVar (d+5)),
    shift_stable (stable_boundVar (d+6)),val_boundVar]


def MUnitToken (M : Model) (t code : M.Num) : Prop :=
  (t=nv M 0∧code=nv M 0)∨(t=nv M 1∧code=nv M 3)∨
  (t=nv M 2∧code=nv M 4)∨(t=nv M 3∧code=nv M 5)∨(t=nv M 4∧code=nv M 1)∨
  (t=nv M 5∧code=nv M 0)∨(t=nv M 6∧code=nv M 3)∨(t=nv M 7∧code=nv M 4)∨
  (t=nv M 8∧code=nv M 4)∨(t=nv M 9∧code=nv M 5)∨(t=nv M 10∧code=nv M 1)

theorem unitToken_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (t code : E) :
    Eval M n s (unitTokenRel t code d)↔MUnitToken M (V M n s d t) (V M n s d code) := by
  change Eval M n s (fixedOr [
    conj (eq t (N 0)) (eq code (N 0)),conj (eq t (N 1)) (eq code (N 3)),
    conj (eq t (N 2)) (eq code (N 4)),conj (eq t (N 3)) (eq code (N 5)),
    conj (eq t (N 4)) (eq code (N 1)),conj (eq t (N 5)) (eq code (N 0)),
    conj (eq t (N 6)) (eq code (N 3)),conj (eq t (N 7)) (eq code (N 4)),
    conj (eq t (N 8)) (eq code (N 4)),conj (eq t (N 9)) (eq code (N 5)),
    conj (eq t (N 10)) (eq code (N 1))] d) ↔ _
  simp only [fixedOr,eval_disj,eval_conj,eval_eqE,eval_false,mval_N,or_false,MUnitToken]

def MCodeBit (M : Model) (code off : M.Num) : Prop :=
  (off=M.zero∧(code=nv M 4∨code=nv M 5))∨
  (off=M.one∧(code=nv M 2∨code=nv M 3))∨
  (off=nv M 2∧(code=M.one∨code=nv M 3∨code=nv M 5))

theorem tokenBit_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (c off : E) :
    Eval M n s (tokenBitRel c off d)↔MCodeBit M (V M n s d c) (V M n s d off) := by
  simp only [tokenBitRel,MCodeBit,eval_disj,eval_conj,eval_eqE,mval_N,mval_zero,mval_one]

def MTokenCount (M : Model) (rows L : M.Num) := M.add (nv M 11) (M.mul rows L)
def MMarkerAddr (M : Model) (rows L : M.Num) := M.mul (nv M 3) (MTokenCount M rows L)

def MFullToken (M : Model) (D rows L t code : M.Num) (Z : M.Str) :=
  MUnitToken M t code∨
    ∃ r,strict M r rows∧∃ k,strict M k L∧t=M.add (M.add (nv M 11) (M.mul r L)) k∧MRowToken M D r L k code Z

def MEmitBit (M : Model) (D rows L j : M.Num) (Z : M.Str) :=
  j=MMarkerAddr M rows L∨
    ∃ t,strict M t (MTokenCount M rows L)∧∃ off,M.le off (nv M 2)∧
      j=M.add (M.mul (nv M 3) t) off∧∃ code,M.le code (nv M 5)∧
        MCodeBit M code off∧MFullToken M D rows L t code Z

set_option maxHeartbeats 4000000 in
theorem fullToken_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (D rows L t code : E)
    (hD : Stable D d) (hr : Stable rows d) (hL : Stable L d) (ht : Stable t d) (hc : Stable code d) :
    Eval M n s (fullTokenRel D rows L t code d)↔
      MFullToken M (V M n s d D) (V M n s d rows) (V M n s d L) (V M n s d t) (V M n s d code) (s 0) := by
  have hrow (i k : M.Num) := rowToken_semI M (push k (push i n)) s (d+2) D (boundVar d) L (boundVar (d+1)) code
    (stable_weaken hD (by omega)) (stable_weaken (stable_boundVar d) (by omega)) (stable_weaken hL (by omega))
    (stable_boundVar (d+1)) (stable_weaken hc (by omega))
  simp only [fullTokenRel,MFullToken,eval_disj,eval_ex,eval_conj,eval_ltI,eval_eqE,unitToken_semI,hrow,
    mval_plus,mval_times,mval_N,shift_stable hr,shift_stable hL,stable_vals_2 hL,stable_vals_2 hD,
    stable_vals_2 ht,stable_vals_2 hc,shift_stable (stable_boundVar d),val_boundVar]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,_,hr,k,_,hk,he,hp⟩;exact ⟨r,hr,k,hk,he,hp⟩
  · rintro ⟨r,hr,k,hk,he,hp⟩;exact ⟨r,hr.1,hr,k,hk.1,hk,he,hp⟩

set_option maxHeartbeats 4000000 in
theorem emitBit_semI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (D rows L j : E)
    (hD : Stable D d) (hr : Stable rows d) (hL : Stable L d) (hj : Stable j d) :
    Eval M n s (emitBitRel j rows L D d)↔
      MEmitBit M (V M n s d D) (V M n s d rows) (V M n s d L) (V M n s d j) (s 0) := by
  have hfull (t off c : M.Num) := fullToken_semI M (push c (push off (push t n))) s (d+3) D rows L (boundVar d) (boundVar (d+2))
    (stable_weaken hD (by omega)) (stable_weaken hr (by omega)) (stable_weaken hL (by omega))
    (stable_weaken (stable_boundVar d) (by omega)) (stable_boundVar (d+2))
  simp only [emitBitRel,MEmitBit,eval_disj,eval_ex,eval_conj,eval_ltI,eval_eqE,tokenBit_semI,hfull,
    markerAddr,tokenCount,MMarkerAddr,MTokenCount,mval_plus,mval_times,mval_N,
    shift_stable hr,shift_stable hL,stable_vals_3 hD,stable_vals_3 hr,stable_vals_3 hL,
    stable_vals_2 hj,shift_stable (stable_boundVar d),stable_vals_2 (stable_boundVar d),
    shift_stable (stable_boundVar (d+1)),val_boundVar]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t,_,ht,off,ho,he,c,hc,hb,hp⟩;exact ⟨t,ht,off,ho,he,c,hc,hb,hp⟩
  · rintro ⟨t,ht,off,ho,he,c,hc,hb,hp⟩;exact ⟨t,ht.1,ht,off,ho,he,c,hc,hb,hp⟩

theorem emit_native_semI (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s emitFormula↔MEmitBit M (n 3) (n 1) (n 2) (n 0) (s 0) :=
  emitBit_semI M n s 0 (free 3) (free 1) (free 2) (free 0) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _)

/-- Every physical output bit (including the final marker) in the actual
raw-token emitter is represented by V0 comprehension and has the precise
model-relative token-coordinate semantics proved above. -/
theorem represented_raw_tokens (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (D rows L : M.Num) (Z : M.Str) :
    ∃ F : M.Str,M.length F=suc M (MMarkerAddr M rows L)∧
      ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j F↔MEmitBit M D rows L j Z) := by
  let n : NEnv M:=fun i=>if i=0 then rows else if i=1 then L else D
  let s : SEnv M:=fun _=>Z
  obtain ⟨F,hl,hb⟩:=emit_v0_exists M H n s
  have he : evalTerm M n s emitBound=suc M (MMarkerAddr M rows L) := by
    simp [emitBound,markerAddr,tokenCount,succ,times,N,plus,free,mul,add,one,numeral,evalTerm,n,suc,mval_C,MMarkerAddr,MTokenCount]
    rfl
  rw [he] at hl hb
  refine ⟨F,hl,?_⟩
  intro j hj
  exact (hb j hj).trans (emit_native_semI M (push j n) s)


section PrefixArithmetic
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

noncomputable def triValue (c : M.Num) := (triangular_totalI F H s c).choose

theorem triValue_eq (c : M.Num) :
    M.add (M.mul (nv M 2) (triValue F H s c)) c=M.mul c c :=
  (triangular_totalI F H s c).choose_spec.2
theorem triValue_bound (c : M.Num) : M.le (triValue F H s c) (M.mul c c) :=
  (triangular_totalI F H s c).choose_spec.1

theorem triValue_unique (c t : M.Num) (h : M.add (M.mul (nv M 2) t) c=M.mul c c) :
    t=triValue F H s c := by
  have hmul:=add_cancel_right F H s _ _ _ (h.trans (triValue_eq F H s c).symm)
  rw [mul_comm F H s (nv M 2) t,mul_comm F H s (nv M 2) (triValue F H s c)] at hmul
  have hrect : M.add (M.mul t (nv M 2)) M.zero=M.add (M.mul (triValue F H s c) (nv M 2)) M.zero :=
    congrArg (fun q=>M.add q M.zero) hmul
  exact (rect_unique_general F H s _ _ _ _ _ (nv_strict F 0 2 (by decide)) (nv_strict F 0 2 (by decide)) hrect).1

theorem triValue_zero : triValue F H s M.zero=M.zero := by
  symm
  apply triValue_unique F H s
  rw [F.B5,F.B3,F.B5]

theorem triValue_add (a b : M.Num) :
    triValue F H s (M.add a b)=M.add (M.add (triValue F H s a) (triValue F H s b)) (M.mul a b) := by
  symm
  apply triValue_unique F H s
  letI : Std.Associative M.add:=⟨add_assoc F H s⟩
  letI : Std.Commutative M.add:=⟨add_comm F H s⟩
  rw [mul_add F H s,mul_add F H s,doubleI F H s (M.mul a b)]
  rw [add_mul F H s,mul_add F H s,mul_add F H s,mul_comm F H s b a]
  have he : M.add (M.add (M.add (M.mul (nv M 2) (triValue F H s a)) (M.mul (nv M 2) (triValue F H s b)))
      (M.add (M.mul a b) (M.mul a b))) (M.add a b) =
      M.add (M.add (M.add (M.mul (nv M 2) (triValue F H s a)) a)
        (M.add (M.mul (nv M 2) (triValue F H s b)) b)) (M.add (M.mul a b) (M.mul a b)) := by ac_rfl
  rw [he,triValue_eq F H s,triValue_eq F H s]
  ac_rfl

theorem triValue_one : triValue F H s M.one=M.zero := by
  symm
  apply triValue_unique F H s
  rw [F.B5,zero_add F H s,mul_oneI F H s]

theorem triValue_succ (a : M.Num) : triValue F H s (suc M a)=M.add (triValue F H s a) a := by
  unfold suc
  rw [triValue_add F H s,triValue_one F H s,F.B3,mul_oneI F H s]

noncomputable def prefValue (start step c : M.Num) :=
  M.add (M.mul c (M.add start (nv M 3))) (M.mul step (triValue F H s c))

theorem prefValue_eq (start step c : M.Num) : prefixEqI M start step c (prefValue F H s start step c) := by
  unfold prefixEqI prefValue
  rw [mul_add F H s,add_assoc F H s]
  have hm : M.mul (nv M 2) (M.mul step (triValue F H s c))=M.mul step (M.mul (nv M 2) (triValue F H s c)) := by
    rw [←mul_assoc F H s,mul_comm F H s (nv M 2) step,mul_assoc F H s]
  rw [hm,←mul_add F H s,triValue_eq F H s]

theorem prefValue_unique (start step c u : M.Num) (h : prefixEqI M start step c u) :
    u=prefValue F H s start step c :=
  prefix_uniqueI F H s u _ step c _ h (prefValue_eq F H s _ _ _)

theorem prefValue_zero (start step : M.Num) : prefValue F H s start step M.zero=M.zero := by
  unfold prefValue;rw [triValue_zero F H s,zero_mul F H s,F.B5,F.B3]

theorem prefValue_succ (start step c : M.Num) :
    prefValue F H s start step (suc M c)=M.add (prefValue F H s start step c)
      (M.add (M.add start (M.mul c step)) (nv M 3)) := by
  unfold prefValue
  rw [suc_mul F H s,triValue_succ F H s]
  simp only [mul_add F H s]
  rw [mul_comm F H s step c]
  letI : Std.Associative M.add:=⟨add_assoc F H s⟩
  letI : Std.Commutative M.add:=⟨add_comm F H s⟩
  ac_rfl

theorem prefValue_add (start step a b : M.Num) :
    prefValue F H s start step (M.add a b)=
      M.add (prefValue F H s start step a) (prefValue F H s (M.add start (M.mul a step)) step b) := by
  unfold prefValue
  rw [add_mul F H s,triValue_add F H s]
  simp only [mul_add F H s]
  have hm : M.mul step (M.mul a b)=M.mul b (M.mul a step) := by
    letI : Std.Associative M.mul:=⟨mul_assoc F H s⟩
    letI : Std.Commutative M.mul:=⟨mul_comm F H s⟩
    ac_rfl
  rw [hm]
  letI : Std.Associative M.add:=⟨add_assoc F H s⟩
  letI : Std.Commutative M.add:=⟨add_comm F H s⟩
  ac_rfl

theorem prefValue_mono (start step i j : M.Num) (h : M.le i j) :
    M.le (prefValue F H s start step i) (prefValue F H s start step j) := by
  obtain ⟨c,he⟩:=(le_difference F H s i j).mp h
  rw [←he,prefValue_add F H s]
  exact F.B8 _ _

theorem prefValue_step_pos (start step i : M.Num) :
    strict M (prefValue F H s start step i) (prefValue F H s start step (suc M i)) := by
  rw [prefValue_succ F H s]
  have hp : strict M M.zero (M.add (M.add start (M.mul i step)) (nv M 3)) :=
    strict_le_trans F H s _ _ _ (nv_strict F 0 3 (by decide)) (by rw [add_comm F H s];exact F.B8 _ _)
  have hh:=add_strict_left F H s M.zero _ (prefValue F H s start step i) hp
  simpa [F.B3] using hh

theorem prefValue_strict (start step i j : M.Num) (h : strict M i j) :
    strict M (prefValue F H s start step i) (prefValue F H s start step j) :=
  strict_le_trans F H s _ _ _ (prefValue_step_pos F H s start step i)
    (prefValue_mono F H s start step _ _ (suc_le_of_strict F _ _ h))


def litLenI (M : Model) (a : M.Num) := M.add a (nv M 3)
def litNameI (M : Model) (start step i : M.Num) := M.add start (M.mul i step)

/-- Every offset in a nonstandard arithmetic-progression literal segment
has an actual model index and local literal offset. The maximal prefix
index is found by bounded comprehension, never by an unbounded sum. -/
theorem prefix_coverI (start step count L z : M.Num)
    (hL : M.le (prefValue F H s start step count) L)
    (hz : strict M z (prefValue F H s start step count)) :
    ∃ i,strict M i count∧∃ off,strict M off (litLenI M (litNameI M start step i))∧
      z=M.add (prefValue F H s start step i) off := by
  let body : Formula:=(existsN (free 1) fun u=>conj (prefixRel (free 2) (free 3) (free 0) u) (le u (free 4))) 0
  let n : NEnv M:=fun i=>if i=0 then L else if i=1 then start else if i=2 then step else z
  have hnt (a : NEnv M) (k : Nat) : evalTerm M a s (natTerm k)=nv M k := mval_C M a s k
  have hsem (i : M.Num) : Eval M (push i n) s body↔
      ∃ u,M.le u L∧prefixEqI M start step i u∧M.le u z := by
    simp [body,existsN,conj,prefixRel,eq,le,plus,times,NativeFormula.and,add,mul,free,N,numeral,
      Eval,evalTerm,push,n,hnt,prefixEqI]
  obtain ⟨Z,hLen,hBit⟩:=(V0.comp_semantics M body (.add (.var 4) .one) (fun i=>if i=4 then count else n i) s).mp
    (H _ (V0.Axiom.compOf (.add (.var 4) .one) body) (fun i=>if i=4 then count else n i) s)
  -- The body reads only parameters 0..3; the bound uses the fresh count.
  change M.le (M.length Z) (suc M count) at hLen
  have hb (i : M.Num) (hi : M.le i count) :
      M.bit i Z↔M.le (prefValue F H s start step i) z := by
    have hsem' : Eval M (push i (fun j=>if j=4 then count else n j)) s body↔
       ∃ u,M.le u L∧prefixEqI M start step i u∧M.le u z := by
      simp [body,existsN,conj,prefixRel,eq,le,plus,times,NativeFormula.and,add,mul,free,N,numeral,
        Eval,evalTerm,push,n,hnt,prefixEqI]
    rw [hBit i ((F.B11 i count).mp hi),hsem']
    constructor
    · rintro ⟨u,hu,he,hz⟩
      exact (prefValue_unique F H s _ _ _ _ he) ▸ hz
    · intro h
      exact ⟨_,le_trans F H s _ _ _ (prefValue_mono F H s _ _ _ _ hi) hL,prefValue_eq F H s _ _ _,h⟩
  have h0 := (hb M.zero (F.B9 _)).mpr (by rw [prefValue_zero F H s];exact F.B9 _)
  have hpos : M.length Z≠M.zero := (F.L1 _ _ h0).2.symm
  obtain ⟨i,_,hiLen⟩:=F.B12 (M.length Z) hpos
  have hiC : M.le i count := le_of_suc_le_suc F _ _ (hiLen ▸ hLen)
  have hiBit:=F.L2 i Z hiLen
  have hiVal:=(hb i hiC).mp hiBit
  have hiNe : i≠count := by
    intro he;subst i
    exact hz.2 (F.B7 _ _ hz.1 hiVal)
  have hi : strict M i count := ⟨hiC,hiNe⟩
  have hnext : ¬M.le (prefValue F H s start step (suc M i)) z := by
    intro hnext
    have hbitNext:=(hb (suc M i) (suc_le_of_strict F _ _ hi)).mpr hnext
    exact (F.L1 _ _ hbitNext).2 hiLen
  have hlt : strict M z (prefValue F H s start step (suc M i)) := by
    rcases F.B10 z (prefValue F H s start step (suc M i)) with h|h
    · exact ⟨h,fun he=>hnext (he ▸ le_refl F _)⟩
    · contradiction
  obtain ⟨off,hoff⟩:=(le_difference F H s _ _).mp hiVal
  have hloc : strict M off (litLenI M (litNameI M start step i)) := by
    apply strict_cancel_add_left F H s (prefValue F H s start step i)
    rw [hoff]
    rw [prefValue_succ F H s] at hlt
    exact hlt
  exact ⟨i,hi,off,hloc,hoff.symm⟩

theorem litAt_insideI (name pol off code : M.Num) (h : MLitAt M name pol off code) :
    strict M off (litLenI M name) := by
  have he : litLenI M name=suc M (M.add name (nv M 2)) := by unfold litLenI;change M.add name (suc M (nv M 2))=_;rw [F.B4]
  rw [he]
  rcases h with ⟨rfl,_⟩|⟨_,ho,_⟩|⟨rfl,_⟩
  · exact (F.B11 _ _).mp (F.B9 _)
  · apply (F.B11 _ _).mp
    exact le_trans F H s _ _ _ ho (by
      have hh:=add_le_add_left F H s (nv M 1) (nv M 2) name (nv_le F 1 2 (by decide))
      rw [nv_one F H s] at hh;exact hh)
  · exact (F.B11 _ _).mp (le_refl F _)

theorem litAt_totalI (name pol off : M.Num) (hp : pol=M.zero∨pol=M.one)
    (ho : strict M off (litLenI M name)) : ∃ code,MLitAt M name pol off code := by
  have he : litLenI M name=suc M (M.add name (nv M 2)) := by unfold litLenI;change M.add name (suc M (nv M 2))=_;rw [F.B4]
  rw [he] at ho
  have ho':= (F.B11 _ _).mpr ho
  have he' : M.add name (nv M 2)=suc M (suc M name) := by
    rw [show nv M 2=suc M (nv M 1) from rfl,F.B4,nv_one F H s];rfl
  rw [he'] at ho'
  by_cases h0 : off=M.zero
  · subst off
    rcases hp with rfl|rfl
    · exact ⟨nv M 3,Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩⟩
    · exact ⟨nv M 2,Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩⟩
  · have hone:=one_le_of_posI F H s _ ⟨F.B9 _,Ne.symm h0⟩
    rcases (le_suc_split F off (suc M name)).mp ho' with h|h
    · exact ⟨nv M 4,Or.inr (Or.inl ⟨hone,h,rfl⟩)⟩
    · exact ⟨nv M 5,Or.inr (Or.inr ⟨h.trans he'.symm,rfl⟩)⟩

theorem litAt_uniqueI (name pol off code code' : M.Num)
    (h : MLitAt M name pol off code) (h' : MLitAt M name pol off code') : code=code' := by
  have h1 : ¬M.le M.one M.zero := by
    intro h;exact one_ne_zero F H s (F.B7 _ _ h (F.B9 _))
  have h2 : M.add name (nv M 2)≠M.zero := (slot0_inside F H s name).2.symm
  have h3 : ¬M.le (M.add name (nv M 2)) (suc M name) := by
    have he : M.add name (nv M 2)=suc M (suc M name) := by
      rw [show nv M 2=suc M (nv M 1) from rfl,F.B4,nv_one F H s];rfl
    rw [he]
    exact not_suc_le_self F _
  rcases h with ⟨h0,(⟨hp,hc⟩|⟨hp,hc⟩)⟩|⟨hlo,hhi,hc⟩|⟨he,hc⟩ <;>
    rcases h' with ⟨h0',(⟨hp',hc'⟩|⟨hp',hc'⟩)⟩|⟨hlo',hhi',hc'⟩|⟨he',hc'⟩
  all_goals try exact hc.trans hc'.symm
  all_goals try exact False.elim (one_ne_zero F H s (hp.symm.trans hp'))
  all_goals try exact False.elim (one_ne_zero F H s (hp'.symm.trans hp))
  all_goals try exact False.elim (h1 (h0 ▸ hlo'))
  all_goals try exact False.elim (h1 (h0' ▸ hlo))
  all_goals try exact False.elim (h2 (he'.symm.trans h0))
  all_goals try exact False.elim (h2 (he.symm.trans h0'))
  all_goals try exact False.elim (h3 (he' ▸ hhi))
  all_goals try exact False.elim (h3 (he ▸ hhi'))


theorem prefValue_const (start c : M.Num) :
    prefValue F H s start M.zero c=M.mul c (M.add start (nv M 3)) := by
  simp [prefValue,zero_mul F H s,F.B3]

/-- A token relation describes an exact marked interval: all coordinates
within it have one token, and no coordinate outside it has a token. -/
def BlockOK (M : Model) (base width : M.Num) (R : M.Num→M.Num→Prop) : Prop :=
  (∀ j code,R j code→M.le base j∧strict M j (M.add base width))∧
  (∀ j,M.le base j→strict M j (M.add base width)→∃ code,R j code)∧
  (∀ j a b,R j a→R j b→a=b)

theorem litBlockOK (base name pol : M.Num) (hp : pol=M.zero∨pol=M.one) :
    BlockOK M base (litLenI M name) (fun j code=>∃ off,j=M.add base off∧MLitAt M name pol off code) := by
  refine ⟨?_,?_,?_⟩
  · rintro j code ⟨off,rfl,h⟩
    exact ⟨F.B8 _ _,add_strict_left F H s _ _ _ (litAt_insideI F H s _ _ _ _ h)⟩
  · intro j hlo hhi
    obtain ⟨off,he⟩:=(le_difference F H s _ _).mp hlo
    have ho : strict M off (litLenI M name) := strict_cancel_add_left F H s base off (litLenI M name) (by simpa [he] using hhi)
    obtain ⟨code,hc⟩:=litAt_totalI F H s name pol off hp ho
    exact ⟨code,off,he.symm,hc⟩
  · rintro j a b ⟨off,he,h⟩ ⟨off',he',h'⟩
    have hh:=add_cancel_left F H s _ _ _ (he.symm.trans he')
    subst off'
    exact litAt_uniqueI F H s _ _ _ _ _ h h'

theorem segAt_insideI (L base start step count pol j code : M.Num)
    (h : MSegAt M L base start step count pol j code) :
    M.le base j∧strict M j (M.add base (prefValue F H s start step count)) := by
  obtain ⟨i,hi,u,hu,he,off,hoff,hj,ht⟩:=h
  have hu':=prefValue_unique F H s _ _ _ _ he
  subst u;subst j
  have hlocal:=litAt_insideI F H s _ _ _ _ ht
  have hstep := add_strict_left F H s _ _ (prefValue F H s start step i) hlocal
  change strict M (M.add (prefValue F H s start step i) off) (M.add (prefValue F H s start step i)
    (litLenI M (litNameI M start step i))) at hstep
  unfold litLenI litNameI at hstep
  rw [←prefValue_succ F H s] at hstep
  have hpre:=strict_le_trans F H s _ _ _ hstep (prefValue_mono F H s _ _ _ _ (suc_le_of_strict F _ _ hi))
  rw [add_assoc F H s]
  exact ⟨F.B8 _ _,add_strict_left F H s _ _ _ hpre⟩

theorem segAt_totalI (L base start step count pol j : M.Num)
    (hL : M.le (prefValue F H s start step count) L) (hp : pol=M.zero∨pol=M.one)
    (hj : M.le base j) (hhi : strict M j (M.add base (prefValue F H s start step count))) :
    ∃ code,MSegAt M L base start step count pol j code := by
  obtain ⟨z,hz⟩:=(le_difference F H s _ _).mp hj
  have hzt:=strict_cancel_add_left F H s base z (prefValue F H s start step count) (by simpa [hz] using hhi)
  obtain ⟨i,hi,off,ho,he⟩:=prefix_coverI F H s start step count L z hL hzt
  obtain ⟨code,hcode⟩:=litAt_totalI F H s (litNameI M start step i) pol off hp ho
  have hu:=le_trans F H s _ _ _ (prefValue_mono F H s _ _ _ _ hi.1) hL
  have hoL : M.le off L := by
    apply le_trans F H s _ _ _ _ (le_trans F H s _ _ _ hzt.1 hL)
    rw [he,add_comm F H s];exact F.B8 _ _
  refine ⟨code,i,hi,_,hu,prefValue_eq F H s _ _ _,off,hoL,?_,hcode⟩
  rw [add_assoc F H s,←he,hz]

theorem segAt_literal_index_uniqueI (start step i i' off off' : M.Num)
    (ho : strict M off (litLenI M (litNameI M start step i)))
    (ho' : strict M off' (litLenI M (litNameI M start step i')))
    (he : M.add (prefValue F H s start step i) off=M.add (prefValue F H s start step i') off') :
    i=i'∧off=off' := by
  have hi : i=i' := by
    by_cases h : i=i'
    · exact h
    · rcases F.B10 i i' with h1|h1
      · have hs:=add_strict_left F H s _ _ (prefValue F H s start step i) ho
        change strict M (M.add (prefValue F H s start step i) off) (M.add (prefValue F H s start step i) (litLenI M (litNameI M start step i))) at hs
        unfold litLenI litNameI at hs
        rw [←prefValue_succ F H s] at hs
        have hm:=prefValue_mono F H s start step _ _ (suc_le_of_strict F _ _ ⟨h1,h⟩)
        have hle:=le_trans F H s _ _ _ hm (F.B8 (prefValue F H s start step i') off')
        exact False.elim ((strict_le_trans F H s _ _ _ hs hle).2 he)
      · have hs:=add_strict_left F H s _ _ (prefValue F H s start step i') ho'
        change strict M (M.add (prefValue F H s start step i') off') (M.add (prefValue F H s start step i') (litLenI M (litNameI M start step i'))) at hs
        unfold litLenI litNameI at hs
        rw [←prefValue_succ F H s] at hs
        have hm:=prefValue_mono F H s start step _ _ (suc_le_of_strict F _ _ ⟨h1,Ne.symm h⟩)
        have hle:=le_trans F H s _ _ _ hm (F.B8 (prefValue F H s start step i) off)
        exact False.elim ((strict_le_trans F H s _ _ _ hs hle).2 he.symm)
  subst i'
  exact ⟨rfl,add_cancel_left F H s _ _ _ he⟩

theorem segAt_uniqueI (L base start step count pol j code code' : M.Num)
    (h : MSegAt M L base start step count pol j code) (h' : MSegAt M L base start step count pol j code') :
    code=code' := by
  obtain ⟨i,hi,u,hu,he,off,ho,hj,ht⟩:=h
  obtain ⟨i',hi',u',hu',he',off',ho',hj',ht'⟩:=h'
  have hu1:=prefValue_unique F H s _ _ _ _ he
  have hu2:=prefValue_unique F H s _ _ _ _ he'
  subst u;subst u'
  have hEq:=hj.symm.trans hj'
  rw [add_assoc F H s,add_assoc F H s] at hEq
  have hEq':=add_cancel_left F H s _ _ _ hEq
  obtain ⟨h1,h2⟩:=segAt_literal_index_uniqueI F H s _ _ _ _ _ _
    (litAt_insideI F H s _ _ _ _ ht) (litAt_insideI F H s _ _ _ _ ht') hEq'
  subst i';subst off'
  exact litAt_uniqueI F H s _ _ _ _ _ ht ht'

theorem segBlockOK (L base start step count pol : M.Num)
    (hL : M.le (prefValue F H s start step count) L) (hp : pol=M.zero∨pol=M.one) :
    BlockOK M base (prefValue F H s start step count) (fun j code=>MSegAt M L base start step count pol j code) :=
  ⟨fun _ _ h=>segAt_insideI F H s _ _ _ _ _ _ _ _ h,
    fun _ h1 h2=>segAt_totalI F H s _ _ _ _ _ _ _ hL hp h1 h2,
    fun _ _ _ h1 h2=>segAt_uniqueI F H s _ _ _ _ _ _ _ _ _ h1 h2⟩

omit F H s in
theorem singleBlockOK (M : Model) (F : BasicFacts M)
    (base c : M.Num) :
    BlockOK M base M.one (fun j code=>j=base∧code=c) := by
  refine ⟨fun j code h=>?_,fun j hl hh=>?_,fun j a b h h'=>h.2.trans h'.2.symm⟩
  · rw [h.1]
    exact ⟨le_refl F _,(F.B11 base base).mp (le_refl F _)⟩
  · have he : j=base := F.B7 _ _ ((F.B11 j base).mpr hh) hl
    exact ⟨c,he,rfl⟩

theorem block_appendI (base a b : M.Num) (P Q : M.Num→M.Num→Prop)
    (hp : BlockOK M base a P) (hq : BlockOK M (M.add base a) b Q) :
    BlockOK M base (M.add a b) (fun j code=>P j code∨Q j code) := by
  refine ⟨?_,?_,?_⟩
  · intro j code h
    rw [←add_assoc F H s]
    rcases h with hp'|hq'
    · have hh:=hp.1 _ _ hp'
      exact ⟨hh.1,strict_le_trans F H s _ _ _ hh.2 (F.B8 _ _)⟩
    · have hh:=hq.1 _ _ hq'
      exact ⟨le_trans F H s _ _ _ (F.B8 _ _) hh.1,hh.2⟩
  · intro j hlo hhi
    rw [←add_assoc F H s] at hhi
    by_cases h : strict M j (M.add base a)
    · obtain ⟨c,hc⟩:=hp.2.1 j hlo h;exact ⟨c,Or.inl hc⟩
    · have hj : M.le (M.add base a) j := by
        rcases F.B10 j (M.add base a) with hl|hr
        · by_cases he : j=M.add base a
          · rw [he];exact le_refl F _
          · exact False.elim (h ⟨hl,he⟩)
        · exact hr
      obtain ⟨c,hc⟩:=hq.2.1 j hj hhi;exact ⟨c,Or.inr hc⟩
  · rintro j x y (ha|ha) (hb|hb)
    · exact hp.2.2 _ _ _ ha hb
    · have h1:=hp.1 _ _ ha;have h2:=hq.1 _ _ hb
      exact False.elim (h1.2.2 (F.B7 _ _ h1.2.1 h2.1))
    · have h1:=hp.1 _ _ hb;have h2:=hq.1 _ _ ha
      exact False.elim (h1.2.2 (F.B7 _ _ h1.2.1 h2.1))
    · exact hq.2.2 _ _ _ ha hb


def RecordLayoutI (L : M.Num) (r : MRec M) (a b j code : M.Num) : Prop :=
  let hb:=M.add M.one (litLenI M r.hn)
  let endb:=M.add hb (prefValue F H s r.x r.step r.count)
  let end3:=M.add endb (M.mul (nv M 3) a)
  let end4:=M.add end3 (M.mul (nv M 4) b)
  (j=M.zero∧code=M.zero)∨
  (∃ off,j=M.add M.one off∧MLitAt M r.hn r.hp off code)∨
  MSegAt M L hb r.x r.step r.count r.pol j code∨
  MSegAt M L endb M.zero M.zero a M.one j code∨
  MSegAt M L end3 M.one M.zero b M.one j code∨
  (j=end4∧code=M.one)

theorem record_layout_length (L : M.Num) (r : MRec M) (u a b : M.Num)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b) :
    let hb:=M.add M.one (litLenI M r.hn)
    let endb:=M.add hb (prefValue F H s r.x r.step r.count)
    let end3:=M.add endb (M.mul (nv M 3) a)
    let end4:=M.add end3 (M.mul (nv M 4) b)
    L=suc M end4 := by
  dsimp only
  have hu:=prefValue_unique F H s _ _ _ _ ha.2.1
  rw [←hu]
  change L=M.add (M.add (M.add (M.add (M.add M.one (M.add r.hn (nv M 3))) u) (M.mul (nv M 3) a)) (M.mul (nv M 4) b)) M.one
  rw [ha.2.2.2.2]
  unfold recordBodyI
  have h5 : nv M 5=M.add (M.add M.one (nv M 3)) M.one := by
    rw [←nv_one F H s,nv_add F,nv_add F]
  rw [h5]
  letI : Std.Associative M.add:=⟨add_assoc F H s⟩
  letI : Std.Commutative M.add:=⟨add_comm F H s⟩
  ac_rfl

theorem record_layout_bounds (L : M.Num) (r : MRec M) (u a b : M.Num)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b) :
    M.le (litLenI M r.hn) L ∧ M.le (prefValue F H s M.zero M.zero a) L ∧
      M.le (prefValue F H s M.one M.zero b) L := by
  have h:=record_layout_length F H s L r u a b ha
  dsimp only at h
  have h1 : M.le (litLenI M r.hn) (M.add M.one (litLenI M r.hn)) := by
    rw [add_comm F H s];exact F.B8 _ _
  have h2 : M.le (M.add M.one (litLenI M r.hn)) L := by
    rw [h]
    exact le_trans F H s _ _ _ (F.B8 _ _) (le_trans F H s _ _ _ (F.B8 _ _) (le_trans F H s _ _ _ (F.B8 _ _) (F.B8 _ _)))
  refine ⟨le_trans F H s _ _ _ h1 h2,?_,?_⟩
  · rw [prefValue_const F H s,zero_add F H s,mul_comm F H s a (nv M 3),h]
    have h3 : M.le (M.mul (nv M 3) a) (M.add (M.add (M.add M.one (litLenI M r.hn)) (prefValue F H s r.x r.step r.count)) (M.mul (nv M 3) a)) := by
      rw [add_comm F H s];exact F.B8 _ _
    exact le_trans F H s _ _ _ h3 (le_trans F H s _ _ _ (F.B8 _ _) (F.B8 _ _))
  · rw [prefValue_const F H s,←nv_one F H s,nv_add F,mul_comm F H s b (nv M 4),h]
    apply le_trans F H s _ _ _ _ (F.B8 _ _)
    rw [add_comm F H s];exact F.B8 _ _

/-- The actual record token formula is exactly the six-block layout
(open, head, literal progression, two padding progressions, close). -/
theorem record_layout_exact (L : M.Num) (r : MRec M) (u a b j code : M.Num)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b) :
    MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b↔RecordLayoutI F H s L r a b j code := by
  have hu:=prefValue_unique F H s _ _ _ _ ha.2.1
  obtain ⟨hhead,haL,hbL⟩:=record_layout_bounds F H s L r u a b ha
  have hlen:=record_layout_length F H s L r u a b ha
  dsimp only at hlen
  unfold MRecordAt RecordLayoutI
  constructor
  · rintro ⟨u',hu',hpre,hL,h⟩
    have he:=prefValue_unique F H s _ _ _ _ hpre
    subst u'
    rcases h with h|⟨off,hoff,ho,ht⟩|h|h|h|⟨hj,hc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨off,ho,ht⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inr
      exact ⟨F.B2 _ _ (hj.trans hlen),hc⟩
  · intro h
    refine ⟨prefValue F H s r.x r.step r.count,hu ▸ ha.1,prefValue_eq F H s _ _ _,hlen,?_⟩
    rcases h with h|⟨off,ho,ht⟩|h|h|h|⟨hj,hc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨off,le_trans F H s _ _ _ (litAt_insideI F H s _ _ _ _ ht).1 hhead,ho,ht⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hj,hlen],hc⟩))))

theorem recordBlockOK (L : M.Num) (r : MRec M) (u a b : M.Num)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b)
    (hp : r.hp=M.zero∨r.hp=M.one) (ht : r.pol=M.zero∨r.pol=M.one) :
    BlockOK M M.zero L (fun j code=>MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b) := by
  let hb:=M.add M.one (litLenI M r.hn)
  let endb:=M.add hb (prefValue F H s r.x r.step r.count)
  let end3:=M.add endb (M.mul (nv M 3) a)
  let end4:=M.add end3 (M.mul (nv M 4) b)
  have h0:=singleBlockOK M F M.zero M.zero
  have h1:=litBlockOK F H s M.one r.hn r.hp hp
  have h01:=block_appendI F H s M.zero M.one (litLenI M r.hn) _ _ h0 (by simpa [zero_add F H s] using h1)
  have h01' : BlockOK M M.zero hb (fun j code=>(j=M.zero∧code=M.zero)∨∃ off,j=M.add M.one off∧MLitAt M r.hn r.hp off code) := h01
  have hu:=prefValue_unique F H s _ _ _ _ ha.2.1
  obtain ⟨_,h3L,h4L⟩:=record_layout_bounds F H s L r u a b ha
  have h2:=segBlockOK F H s L hb r.x r.step r.count r.pol (hu ▸ ha.1) ht
  have h012:=block_appendI F H s M.zero hb (prefValue F H s r.x r.step r.count) _ _ h01' (by simpa [zero_add F H s] using h2)
  have h3:=segBlockOK F H s L endb M.zero M.zero a M.one h3L (Or.inr rfl)
  rw [prefValue_const F H s,zero_add F H s,mul_comm F H s a (nv M 3)] at h3
  have h0123:=block_appendI F H s M.zero endb (M.mul (nv M 3) a) _ _ h012 (by simpa [zero_add F H s] using h3)
  have h4:=segBlockOK F H s L end3 M.one M.zero b M.one h4L (Or.inr rfl)
  rw [prefValue_const F H s,←nv_one F H s,nv_add F,mul_comm F H s b (nv M 4)] at h4
  rw [nv_one F H s] at h4
  have h01234:=block_appendI F H s M.zero end3 (M.mul (nv M 4) b) _ _ h0123 (by simpa [zero_add F H s] using h4)
  have h5:=singleBlockOK M F end4 M.one
  have hAll:=block_appendI F H s M.zero end4 M.one _ _ h01234 (by simpa [zero_add F H s] using h5)
  have hlen : L=M.add end4 M.one:=record_layout_length F H s L r u a b ha
  rw [←hlen] at hAll
  have hrel : ∀ j code,(MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b) ↔
      (((((j=M.zero∧code=M.zero)∨(∃ off,j=M.add M.one off∧MLitAt M r.hn r.hp off code))∨
        MSegAt M L hb r.x r.step r.count r.pol j code)∨MSegAt M L endb M.zero M.zero a M.one j code)∨
        MSegAt M L end3 M.one M.zero b M.one j code)∨(j=end4∧code=M.one) := by
    intro j c
    rw [record_layout_exact F H s L r u a b j c ha]
    simp only [RecordLayoutI,hb,endb,end3,end4,or_assoc]
  exact ⟨fun j c h=>hAll.1 _ _ ((hrel j c).mp h),
    fun j h1 h2=>by obtain ⟨c,hc⟩:=hAll.2.1 _ h1 h2;exact ⟨c,(hrel j c).mpr hc⟩,
    fun j a b h1 h2=>hAll.2.2 _ _ _ ((hrel j a).mp h1) ((hrel j b).mp h2)⟩


/-- Literal recognition on the actual token stream: sign, all intervening
strokes, and terminator, with unary zero-based variable name. -/
def RawLiteralI (M : Model) (Q : M.Num→M.Num→Prop) (posn name pol : M.Num) : Prop :=
  (pol=M.zero∧Q posn (nv M 3)∨pol=M.one∧Q posn (nv M 2))∧
  Q (M.add posn (M.add name (nv M 2))) (nv M 5)∧
  ∀ off,M.le M.one off→M.le off (suc M name)→Q (M.add posn off) (nv M 4)

def RawHitI (M : Model) (Q : M.Num→M.Num→Prop) (a : M.Num→Prop) : Prop :=
  ∃ posn name pol,RawLiteralI M Q posn name pol∧(a name↔pol=M.one)

omit H s in
theorem rawLiteral_from_litAt (Q : M.Num→M.Num→Prop) (posn name pol : M.Num) (hp : pol=M.zero∨pol=M.one)
    (h : ∀ off code,MLitAt M name pol off code→Q (M.add posn off) code) :
    RawLiteralI M Q posn name pol := by
  refine ⟨?_,?_,?_⟩
  · rcases hp with rfl|rfl
    · exact Or.inl ⟨rfl,by simpa [F.B3] using h M.zero (nv M 3) (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)⟩
    · exact Or.inr ⟨rfl,by simpa [F.B3] using h M.zero (nv M 2) (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)⟩
  · exact h _ _ (Or.inr (Or.inr ⟨rfl,rfl⟩))
  · intro off hlo hhi
    exact h _ _ (Or.inr (Or.inl ⟨hlo,hhi,rfl⟩))

theorem rawLiteral_name_unique (Q : M.Num→M.Num→Prop) (posn name name' pol pol' : M.Num)
    (hu : ∀ j c c',Q j c→Q j c'→c=c')
    (h : RawLiteralI M Q posn name pol) (h' : RawLiteralI M Q posn name' pol') :
    name=name'∧pol=pol' := by
  have hname : name=name' := by
    by_cases he : name=name'
    · exact he
    · have hc (x y : M.Num) (hlt : strict M x y) :
          M.le M.one (M.add x (nv M 2))∧M.le (M.add x (nv M 2)) (suc M y) := by
        have hlo := le_trans F H s M.one (nv M 2) (M.add x (nv M 2)) (by rw [←nv_one F H s]; exact nv_le F 1 2 (by decide))
          (by rw [add_comm F H s];exact F.B8 _ _)
        have he' : M.add x (nv M 2)=suc M (suc M x) := by
          rw [show nv M 2=suc M (nv M 1) from rfl,F.B4,nv_one F H s];rfl
        rw [he']
        exact ⟨he' ▸ hlo,suc_le_suc F _ _ (suc_le_of_strict F _ _ hlt)⟩
      rcases F.B10 name name' with hle|hle
      · have hh:=hc name name' ⟨hle,he⟩
        exact False.elim (nv_ne F 5 4 (by decide) (hu _ _ _ h.2.1 (h'.2.2 _ hh.1 hh.2)))
      · have hh:=hc name' name ⟨hle,Ne.symm he⟩
        exact False.elim (nv_ne F 5 4 (by decide) (hu _ _ _ h'.2.1 (h.2.2 _ hh.1 hh.2)))
  refine ⟨hname,?_⟩
  rcases h.1 with ⟨rfl,hs⟩|⟨rfl,hs⟩ <;> rcases h'.1 with ⟨rfl,hs'⟩|⟨rfl,hs'⟩
  · rfl
  · exact False.elim (nv_ne F 3 2 (by decide) (hu _ _ _ hs hs'))
  · exact False.elim (nv_ne F 2 3 (by decide) (hu _ _ _ hs hs'))
  · rfl

theorem litAt_sign_inv (name pol off p : M.Num)
    (hp : p=M.zero∨p=M.one)
    (h : MLitAt M name pol off (if p=M.zero then nv M 3 else nv M 2)) :
    off=M.zero∧pol=p := by
  rcases hp with rfl|rfl
  · simp only [if_pos rfl] at h
    rcases h with ⟨h0,(⟨hp,hc⟩|⟨hp,hc⟩)⟩|⟨_,_,hc⟩|⟨_,hc⟩
    · exact False.elim (nv_ne F 3 2 (by decide) hc)
    · exact ⟨h0,hp⟩
    · exact False.elim (nv_ne F 3 4 (by decide) hc)
    · exact False.elim (nv_ne F 3 5 (by decide) hc)
  · simp only [if_neg (one_ne_zero F H s)] at h
    rcases h with ⟨h0,(⟨hp,hc⟩|⟨hp,hc⟩)⟩|⟨_,_,hc⟩|⟨_,hc⟩
    · exact ⟨h0,hp⟩
    · exact False.elim (nv_ne F 2 3 (by decide) hc)
    · exact False.elim (nv_ne F 2 4 (by decide) hc)
    · exact False.elim (nv_ne F 2 5 (by decide) hc)

theorem seg_literalI (L base start step count pol i : M.Num)
    (hL : M.le (prefValue F H s start step count) L) (hi : strict M i count)
    (hp : pol=M.zero∨pol=M.one) :
    RawLiteralI M (fun j code=>MSegAt M L base start step count pol j code)
      (M.add base (prefValue F H s start step i)) (litNameI M start step i) pol := by
  apply rawLiteral_from_litAt F _ _ _ _ hp
  intro off code h
  have hpre:=prefValue_mono F H s start step i count hi.1
  have hu:=le_trans F H s _ _ _ hpre hL
  have hoff:=litAt_insideI F H s _ _ _ _ h
  have hlen : M.le (litLenI M (litNameI M start step i)) L := by
    have hh:=prefValue_mono F H s start step (suc M i) count (suc_le_of_strict F _ _ hi)
    rw [prefValue_succ F H s] at hh
    have hb : M.le (litLenI M (litNameI M start step i)) (M.add (prefValue F H s start step i) (litLenI M (litNameI M start step i))) := by
      rw [add_comm F H s];exact F.B8 _ _
    exact le_trans F H s _ _ _ hb (le_trans F H s _ _ _ hh hL)
  exact ⟨i,hi,_,hu,prefValue_eq F H s _ _ _,off,le_trans F H s _ _ _ hoff.1 hlen,rfl,h⟩

omit F H s in
theorem rawLiteral_mono (M : Model) (P Q : M.Num→M.Num→Prop) (posn name pol : M.Num)
    (hm : ∀ j c,P j c→Q j c) (h : RawLiteralI M P posn name pol) :
    RawLiteralI M Q posn name pol := by
  refine ⟨?_,hm _ _ h.2.1,fun off hlo hhi=>hm _ _ (h.2.2 off hlo hhi)⟩
  rcases h.1 with ⟨hp,h⟩|⟨hp,h⟩
  · exact Or.inl ⟨hp,hm _ _ h⟩
  · exact Or.inr ⟨hp,hm _ _ h⟩

theorem seg_sign_invI (L base start step count pol posn p : M.Num)
    (hp : p=M.zero∨p=M.one)
    (h : MSegAt M L base start step count pol posn (if p=M.zero then nv M 3 else nv M 2)) :
    ∃ i,strict M i count∧posn=M.add base (prefValue F H s start step i)∧pol=p := by
  obtain ⟨i,hi,u,hu,hpre,off,ho,hj,hl⟩:=h
  obtain ⟨h0,hpol⟩:=litAt_sign_inv F H s _ _ _ _ hp hl
  have hu':=prefValue_unique F H s _ _ _ _ hpre
  rw [hu',h0,F.B3] at hj
  exact ⟨i,hi,hj,hpol⟩

/- The actual raw-literal verifier on a single emitted clause is exactly
the original semantic clause truth, with false padding literals ignored.
Every sign must be an actual head/tail/padding sign, and a spurious longer
or shorter unary name is ruled out by a physical stroke/terminator clash. -/
set_option maxHeartbeats 4000000 in
theorem record_rawHit_exactI (L : M.Num) (r : MRec M) (u a b : M.Num) (A : M.Num→Prop)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b)
    (hp : r.hp=M.zero∨r.hp=M.one) (ht : r.pol=M.zero∨r.pol=M.one)
    (h0 : ¬A M.zero) (h1 : ¬A M.one) :
    RawHitI M (fun j code=>MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b) A↔MRecSat M A r := by
  let Q:=fun j code=>RecordLayoutI F H s L r a b j code
  let R:=fun j code=>MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b
  have hQR : ∀ j c,Q j c↔R j c := fun j c=>(record_layout_exact F H s L r u a b j c ha).symm
  have huniq:= (recordBlockOK F H s L r u a b ha hp ht).2.2
  let hb:=M.add M.one (litLenI M r.hn)
  let endb:=M.add hb (prefValue F H s r.x r.step r.count)
  let end3:=M.add endb (M.mul (nv M 3) a)
  have hu:=prefValue_unique F H s _ _ _ _ ha.2.1
  obtain ⟨_,h3L,h4L⟩:=record_layout_bounds F H s L r u a b ha
  have headLit : RawLiteralI M R M.one r.hn r.hp := by
    apply rawLiteral_from_litAt F R M.one r.hn r.hp hp
    intro off c h
    exact (hQR _ _).mp (Or.inr (Or.inl ⟨off,rfl,h⟩))
  have tailLit (i : M.Num) (hi : strict M i r.count) :
      RawLiteralI M R (M.add hb (prefValue F H s r.x r.step i)) (litNameI M r.x r.step i) r.pol :=
    rawLiteral_mono M _ _ _ _ _ (fun j c h=>(hQR j c).mp (Or.inr (Or.inr (Or.inl h))))
      (seg_literalI F H s L hb r.x r.step r.count r.pol i (hu ▸ ha.1) hi ht)
  have pad3Lit (i : M.Num) (hi : strict M i a) :
      RawLiteralI M R (M.add endb (prefValue F H s M.zero M.zero i)) M.zero M.one := by
    have h:=rawLiteral_mono M _ _ _ _ _ (fun j c h=>(hQR j c).mp (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      (seg_literalI F H s L endb M.zero M.zero a M.one i h3L hi (Or.inr rfl))
    simpa [litNameI,F.B5,F.B3] using h
  have pad4Lit (i : M.Num) (hi : strict M i b) :
      RawLiteralI M R (M.add end3 (prefValue F H s M.one M.zero i)) M.one M.one := by
    have h:=rawLiteral_mono M _ _ _ _ _ (fun j c h=>(hQR j c).mp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      (seg_literalI F H s L end3 M.one M.zero b M.one i h4L hi (Or.inr rfl))
    simpa [litNameI,F.B5,F.B3] using h
  constructor
  · rintro ⟨posn,name,p,hLit,hSat⟩
    have hsign : p=M.zero∨p=M.one := by rcases hLit.1 with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
    have hS : R posn (if p=M.zero then nv M 3 else nv M 2) := by
      rcases hLit.1 with ⟨rfl,h⟩|⟨rfl,h⟩
      · simpa using h
      · simpa [one_ne_zero F H s] using h
    have no0 : (if p=M.zero then nv M 3 else nv M 2)≠M.zero := by
      split <;> exact nv_ne F _ 0 (by decide)
    have no1 : (if p=M.zero then nv M 3 else nv M 2)≠M.one := by
      rw [←nv_one F H s];split <;> exact nv_ne F _ 1 (by decide)
    rcases (hQR _ _).mpr hS with ⟨_,he⟩|⟨off,hat,h⟩|h|h|h|⟨_,he⟩
    · exact False.elim (no0 he)
    · obtain ⟨hoff,hp'⟩:=litAt_sign_inv F H s _ _ _ _ hsign h
      rw [hoff,F.B3] at hat
      subst posn
      obtain ⟨hn,hpol⟩:=rawLiteral_name_unique F H s R _ _ _ _ _ huniq hLit headLit
      subst name;subst p
      exact Or.inl hSat
    · obtain ⟨i,hi,he,hpol⟩:=seg_sign_invI F H s _ _ _ _ _ _ _ _ hsign h
      subst posn
      obtain ⟨hn,hp'⟩:=rawLiteral_name_unique F H s R _ _ _ _ _ huniq hLit (tailLit i hi)
      subst name;subst p
      exact Or.inr ⟨i,hi,hSat⟩
    · obtain ⟨i,hi,he,hpol⟩:=seg_sign_invI F H s _ _ _ _ _ _ _ _ hsign h
      subst posn
      obtain ⟨hn,hp'⟩:=rawLiteral_name_unique F H s R _ _ _ _ _ huniq hLit (pad3Lit i hi)
      subst name;subst p
      exact False.elim (h0 (hSat.mpr rfl))
    · obtain ⟨i,hi,he,hpol⟩:=seg_sign_invI F H s _ _ _ _ _ _ _ _ hsign h
      subst posn
      obtain ⟨hn,hp'⟩:=rawLiteral_name_unique F H s R _ _ _ _ _ huniq hLit (pad4Lit i hi)
      subst name;subst p
      exact False.elim (h1 (hSat.mpr rfl))
    · exact False.elim (no1 he)
  · rintro (h|⟨i,hi,h⟩)
    · exact ⟨M.one,r.hn,r.hp,headLit,h⟩
    · exact ⟨_,_,_,tailLit i hi,h⟩


theorem unitBlockOKI : BlockOK M M.zero (nv M 11) (MUnitToken M) := by
  refine ⟨?_,?_,?_⟩
  · intro j c h
    unfold MUnitToken at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h <;> rw [h.1] <;>
      exact ⟨F.B9 _,by rw [zero_add F H s];exact nv_strict F _ _ (by decide)⟩
  · intro j hlo hhi
    rw [zero_add F H s] at hhi
    obtain ⟨i,hi,rfl⟩:=numeral_strict_exhaust F j 11 hhi
    have he : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10 := by omega
    rcases he with h|h|h|h|h|h|h|h|h|h|h <;> subst i <;>
      simp [MUnitToken,nv_eq_iffI F]
  · intro j a b h h'
    have hh : strict M j (nv M 11) := by
      unfold MUnitToken at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h <;> rw [h.1] <;> exact nv_strict F _ _ (by decide)
    obtain ⟨i,hi,rfl⟩:=numeral_strict_exhaust F j 11 hh
    have he : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10 := by omega
    rcases he with h|h|h|h|h|h|h|h|h|h|h <;> subst i <;>
      simp [MUnitToken,nv_eq_iffI F] at h h' <;> exact h.trans h'.symm

/-- Every address in the record rectangle, including nonstandard rows,
has the unique actual token contributed by that row. -/
theorem fullToken_at_rowI (D rows L r k code : M.Num) (Z : M.Str)
    (hr : strict M r rows) (hk : strict M k L) :
    MFullToken M D rows L (M.add (M.add (nv M 11) (M.mul r L)) k) code Z↔MRowToken M D r L k code Z := by
  constructor
  · rintro (h|⟨r',hr',k',hk',he,hp⟩)
    · have hi := (unitBlockOKI F H s).1 _ _ h
      rw [zero_add F H s] at hi
      have hge : M.le (nv M 11) (M.add (M.add (nv M 11) (M.mul r L)) k) :=
        le_trans F H s _ _ _ (F.B8 _ _) (F.B8 _ _)
      exact False.elim (hi.2.2 (F.B7 _ _ hi.2.1 hge))
    · rw [add_assoc F H s,add_assoc F H s] at he
      have hEq:=add_cancel_left F H s _ _ _ he
      obtain ⟨h1,h2⟩:=rect_unique_general F H s _ _ _ _ _ hk hk' hEq
      subst r';subst k';exact hp
  · exact fun h=>Or.inr ⟨r,hr,k,hk,rfl,h⟩

theorem fullToken_uniqueI (D rows L : M.Num) (Z : M.Str)
    (hRows : ∀ r,strict M r rows→BlockOK M M.zero L (fun k code=>MRowToken M D r L k code Z)) :
    ∀ t c c',MFullToken M D rows L t c Z→MFullToken M D rows L t c' Z→c=c' := by
  intro t c c' h h'
  rcases h with h|⟨r,hr,k,hk,he,h⟩
  · rcases h' with h'|⟨r,hr,k,hk,he,h'⟩
    · exact (unitBlockOKI F H s).2.2 _ _ _ h h'
    · have hh:=(unitBlockOKI F H s).1 _ _ h
      rw [zero_add F H s,he] at hh
      have hge : M.le (nv M 11) (M.add (M.add (nv M 11) (M.mul r L)) k) := le_trans F H s _ _ _ (F.B8 _ _) (F.B8 _ _)
      exact False.elim (hh.2.2 (F.B7 _ _ hh.2.1 hge))
  · subst t
    exact (hRows r hr).2.2 _ _ _ h ((fullToken_at_rowI F H s D rows L r k c' Z hr hk).mp h')

theorem fullToken_totalI (D rows L : M.Num) (Z : M.Str) (hL : strict M M.zero L)
    (hRows : ∀ r,strict M r rows→BlockOK M M.zero L (fun k code=>MRowToken M D r L k code Z)) :
    ∀ t,strict M t (MTokenCount M rows L)→∃ c,MFullToken M D rows L t c Z := by
  intro t ht
  by_cases h : strict M t (nv M 11)
  · obtain ⟨c,hc⟩:=(unitBlockOKI F H s).2.1 t (F.B9 _) (by simpa [zero_add F H s] using h)
    exact ⟨c,Or.inl hc⟩
  · have hge : M.le (nv M 11) t := by
      rcases F.B10 t (nv M 11) with h1|h1
      · by_cases he : t=nv M 11
        · rw [he];exact le_refl F _
        · exact False.elim (h ⟨h1,he⟩)
      · exact h1
    obtain ⟨j,hj⟩:=(le_difference F H s _ _).mp hge
    have hj':strict M j (M.mul rows L) := strict_cancel_add_left F H s (nv M 11) j (M.mul rows L) (by rw [hj];exact ht)
    obtain ⟨r,hr,k,hk,hqr⟩:=ATGPaperIIICNBare.divmod_total F H s j L hL
    have he:=hqr.1
    rw [mul_comm F H s L r] at he
    have hr' : strict M r rows := by
      by_cases hr' : strict M r rows
      · exact hr'
      · have hle : M.le rows r := by
          rcases F.B10 r rows with h1|h1
          · by_cases he : r=rows
            · rw [he];exact le_refl F _
            · exact False.elim (hr' ⟨h1,he⟩)
          · exact h1
        have hmul:=mul_mono F H s _ _ L hle
        have hh:=le_trans F H s _ _ _ hmul (F.B8 (M.mul r L) k)
        rw [←he] at hh
        exact False.elim (hj'.2 (F.B7 _ _ hj'.1 hh))
    obtain ⟨c,hc⟩:=(hRows r hr').2.1 k (F.B9 _) (by simpa [zero_add F H s] using hqr.2)
    refine ⟨c,Or.inr ⟨r,hr',k,hqr.2,?_,hc⟩⟩
    rw [add_assoc F H s,←he,hj]

/-- The model emitted word's three actual bits at an occupied token
coordinate agree with the six-token binary code. -/
def RawCodeI (M : Model) (F : M.Str) (t c : M.Num) : Prop :=
  ∀ off,M.le off (nv M 2)→(M.bit (M.add (M.mul (nv M 3) t) off) F↔MCodeBit M c off)

theorem emitted_rawCodeI (D rows L : M.Num) (Z : M.Str) (V : M.Str)
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z))
    (huniq : ∀ t c c',MFullToken M D rows L t c Z→MFullToken M D rows L t c' Z→c=c')
    (t c : M.Num) (ht : strict M t (MTokenCount M rows L)) (hc : M.le c (nv M 5))
    (hTok : MFullToken M D rows L t c Z) : RawCodeI M V t c := by
  intro off ho
  have ho' : strict M off (nv M 3):=(F.B11 off (nv M 2)).mp ho
  have hj : strict M (M.add (M.mul (nv M 3) t) off) (MMarkerAddr M rows L) := by
    rw [mul_comm F H s (nv M 3) t,MMarkerAddr,mul_comm F H s (nv M 3) (MTokenCount M rows L)]
    exact strict_le_trans F H s _ _ _ (rect_inside_general F H s t t off (nv M 3) (le_refl F _) ho')
      (mul_mono F H s _ _ _ (suc_le_of_strict F _ _ ht))
  have hj':strict M (M.add (M.mul (nv M 3) t) off) (suc M (MMarkerAddr M rows L)) :=
    strict_le_trans F H s _ _ _ hj (le_suc F _ _ (le_refl F _))
  rw [hbits _ hj']
  constructor
  · rintro (he|⟨t',ht',off',ho',he,c',hc',hb,hTok'⟩)
    · exact False.elim (hj.2 he)
    · rw [mul_comm F H s (nv M 3) t,mul_comm F H s (nv M 3) t'] at he
      obtain ⟨h1,h2⟩:=rect_unique_general F H s _ _ _ _ _ ((F.B11 off (nv M 2)).mp ho) ((F.B11 off' (nv M 2)).mp ho') he
      subst t';subst off'
      have h3:=huniq t c c' hTok hTok'
      subst c';exact hb
  · intro hb
    exact Or.inr ⟨t,ht,off,ho,rfl,c,hc,hb,hTok⟩


theorem rawCode_uniqueI (Q : M.Str) (t c c' : M.Num) (hc : M.le c (nv M 5)) (hc' : M.le c' (nv M 5))
    (h : RawCodeI M Q t c) (h' : RawCodeI M Q t c') : c=c' := by
  obtain ⟨i,hi,rfl⟩:=numeral_exhaust F c 5 hc
  obtain ⟨j,hj,rfl⟩:=numeral_exhaust F c' 5 hc'
  have h0 := (h M.zero (F.B9 _)).symm.trans (h' M.zero (F.B9 _))
  have h1le : M.le M.one (nv M 2) := by rw [←nv_one F H s];exact nv_le F 1 2 (by decide)
  have h1 := (h M.one h1le).symm.trans (h' M.one h1le)
  have h2 := (h (nv M 2) (le_refl F _)).symm.trans (h' (nv M 2) (le_refl F _))
  have hi' : i=0∨i=1∨i=2∨i=3∨i=4∨i=5 := by omega
  have hj' : j=0∨j=1∨j=2∨j=3∨j=4∨j=5 := by omega
  rcases hi' with hi|hi|hi|hi|hi|hi <;> subst i <;>
    rcases hj' with hj|hj|hj|hj|hj|hj <;> subst j <;>
    simp [MCodeBit,show M.zero=nv M 0 from rfl,←nv_one F H s,nv_eq_iffI F] at h0 h1 h2 ⊢

omit H s in
theorem litAt_code_boundI (name pol j c : M.Num) (h : MLitAt M name pol j c) : M.le c (nv M 5) := by
  rcases h with ⟨_,(⟨_,h⟩|⟨_,h⟩)⟩|⟨_,_,h⟩|⟨_,h⟩ <;>
    rw [h] <;> exact nv_le F _ _ (by decide)

theorem segAt_code_boundI (L base start step count pol j c : M.Num) (h : MSegAt M L base start step count pol j c) :
    M.le c (nv M 5) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩:=h
  exact litAt_code_boundI F _ _ _ _ h

theorem recAt_code_boundI (L hn hp x step count pol a b j c : M.Num)
    (h : MRecordAt M j c L hn hp x step count pol a b) : M.le c (nv M 5) := by
  obtain ⟨_,_,_,_,h⟩:=h
  rcases h with ⟨_,h⟩|⟨_,_,_,h⟩|h|h|h|⟨_,h⟩
  · rw [h];exact F.B9 _
  · exact litAt_code_boundI F _ _ _ _ h
  · exact segAt_code_boundI F H s _ _ _ _ _ _ _ _ h
  · exact segAt_code_boundI F H s _ _ _ _ _ _ _ _ h
  · exact segAt_code_boundI F H s _ _ _ _ _ _ _ _ h
  · rw [h,←nv_one F H s];exact nv_le F 1 5 (by decide)

theorem fullToken_boundI (D rows L t c : M.Num) (Z : M.Str) (h : MFullToken M D rows L t c Z) :
    M.le c (nv M 5) := by
  rcases h with h|⟨r,hr,k,hk,he,h⟩
  · unfold MUnitToken at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h <;> rw [h.2] <;> exact nv_le F _ _ (by decide)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩:=h
    exact recAt_code_boundI F H s _ _ _ _ _ _ _ _ _ _ _ h

theorem fullToken_from_bitsI (D rows L t c : M.Num) (Z V : M.Str) (hL : strict M M.zero L)
    (hRows : ∀ r,strict M r rows→BlockOK M M.zero L (fun k code=>MRowToken M D r L k code Z))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z))
    (ht : strict M t (MTokenCount M rows L)) (hc : M.le c (nv M 5)) :
    MFullToken M D rows L t c Z↔RawCodeI M V t c := by
  have hu:=fullToken_uniqueI F H s D rows L Z hRows
  constructor
  · exact emitted_rawCodeI F H s D rows L Z V hbits hu t c ht hc
  · intro h
    obtain ⟨c',hTok⟩:=fullToken_totalI F H s D rows L Z hL hRows t ht
    have hc':=fullToken_boundI F H s _ _ _ _ _ _ hTok
    have hRaw:=emitted_rawCodeI F H s D rows L Z V hbits hu t c' ht hc' hTok
    have he:=rawCode_uniqueI F H s _ _ _ _ hc hc' h hRaw
    exact he ▸ hTok

/-- A token at any physical row address is exactly the corresponding
literal record token when the actual emitted raw word is decoded. -/
theorem rowToken_from_raw_bitsI (D rows L r k c : M.Num) (Z V : M.Str) (hL : strict M M.zero L)
    (hRows : ∀ r,strict M r rows→BlockOK M M.zero L (fun k code=>MRowToken M D r L k code Z))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z))
    (hr : strict M r rows) (hk : strict M k L) (hc : M.le c (nv M 5)) :
    MRowToken M D r L k c Z↔RawCodeI M V (M.add (M.add (nv M 11) (M.mul r L)) k) c := by
  rw [←fullToken_at_rowI F H s D rows L r k c Z hr hk]
  apply fullToken_from_bitsI F H s D rows L _ _ Z V hL hRows hbits _ hc
  unfold MTokenCount
  rw [add_assoc F H s]
  apply add_strict_left F H s
  exact strict_le_trans F H s _ _ _ (rect_inside_general F H s r r k L (le_refl F _) hk)
    (mul_mono F H s _ _ _ (suc_le_of_strict F _ _ hr))


/-- Actual physical raw-token predicate restricted to one emitted row. -/
def PhysicalRowCode (M : Model) (V : M.Str) (L row k c : M.Num) : Prop :=
  strict M k L∧M.le c (nv M 5)∧RawCodeI M V (M.add (M.add (nv M 11) (M.mul row L)) k) c

theorem physical_record_codeI (D rows L row : M.Num) (Z V : M.Str) (r : MRec M) (u a b : M.Num)
    (hL : strict M M.zero L)
    (hRows : ∀ i,strict M i rows→BlockOK M M.zero L (fun k c=>MRowToken M D i L k c Z))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z))
    (hr : strict M row rows) (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b)
    (hp : r.hp=M.zero∨r.hp=M.one) (ht : r.pol=M.zero∨r.pol=M.one)
    (hrow : ∀ k c,MRowToken M D row L k c Z↔MRecordAt M k c L r.hn r.hp r.x r.step r.count r.pol a b) :
    ∀ k c,PhysicalRowCode M V L row k c↔MRecordAt M k c L r.hn r.hp r.x r.step r.count r.pol a b := by
  intro k c
  constructor
  · rintro ⟨hk,hc,h⟩
    exact (hrow k c).mp ((rowToken_from_raw_bitsI F H s D rows L row k c Z V hL hRows hbits hr hk hc).mpr h)
  · intro h
    have hi := (recordBlockOK F H s L r u a b ha hp ht).1 _ _ h
    rw [zero_add F H s] at hi
    have hc:=recAt_code_boundI F H s _ _ _ _ _ _ _ _ _ _ _ h
    exact ⟨hi.2,hc,(rowToken_from_raw_bitsI F H s D rows L row k c Z V hL hRows hbits hr hi.2 hc).mp ((hrow k c).mpr h)⟩

/-- Exact satisfiability of a represented emitted clause under the raw
physical sign/stroke/terminator verifier, with the actual marked
assignment's variable bits and both false padding values. -/
theorem physical_raw_clause_satI (D rows L row : M.Num) (Z V A : M.Str) (r : MRec M) (u a b : M.Num)
    (hL : strict M M.zero L)
    (hRows : ∀ i,strict M i rows→BlockOK M M.zero L (fun k c=>MRowToken M D i L k c Z))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z))
    (hr : strict M row rows) (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b)
    (hp : r.hp=M.zero∨r.hp=M.one) (ht : r.pol=M.zero∨r.pol=M.one)
    (hrow : ∀ k c,MRowToken M D row L k c Z↔MRecordAt M k c L r.hn r.hp r.x r.step r.count r.pol a b)
    (h0 : ¬M.bit M.zero A) (h1 : ¬M.bit M.one A) :
    RawHitI M (PhysicalRowCode M V L row) (fun name=>M.bit name A)↔MRecSat M (fun name=>M.bit name A) r := by
  have he:=physical_record_codeI F H s D rows L row Z V r u a b hL hRows hbits hr ha hp ht hrow
  have hh:=record_rawHit_exactI F H s L r u a b (fun name=>M.bit name A) ha hp ht h0 h1
  constructor
  · rintro ⟨i,n,p,h,hy⟩
    exact hh.mp ⟨i,n,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mp h) h,hy⟩
  · intro h
    obtain ⟨i,n,p,h,hy⟩:=hh.mpr h
    exact ⟨i,n,p,rawLiteral_mono M _ _ _ _ _ (fun j c h=>(he j c).mpr h) h,hy⟩

end PrefixArithmetic
#print axioms eval_leE
#print axioms eval_bitE
#print axioms litAt_semI
#print axioms prefixRel_semI
#print axioms segAt_semI
#print axioms recordAt_semI
#print axioms stable_vals_5
#print axioms stable_vals_6
#print axioms stable_vals_7
#print axioms stable_vals_8
#print axioms rowToken_semI
#print axioms unitToken_semI
#print axioms tokenBit_semI
#print axioms fullToken_semI
#print axioms emitBit_semI
#print axioms emit_native_semI
#print axioms represented_raw_tokens
#print axioms triValue_eq
#print axioms triValue_bound
#print axioms triValue_unique
#print axioms triValue_zero
#print axioms triValue_add
#print axioms triValue_one
#print axioms triValue_succ
#print axioms prefValue_eq
#print axioms prefValue_unique
#print axioms prefValue_zero
#print axioms prefValue_succ
#print axioms prefValue_add
#print axioms prefValue_mono
#print axioms prefValue_step_pos
#print axioms prefValue_strict
#print axioms prefix_coverI
#print axioms litAt_insideI
#print axioms litAt_totalI
#print axioms litAt_uniqueI
#print axioms prefValue_const
#print axioms litBlockOK
#print axioms segAt_insideI
#print axioms segAt_totalI
#print axioms segAt_literal_index_uniqueI
#print axioms segAt_uniqueI
#print axioms segBlockOK
#print axioms singleBlockOK
#print axioms block_appendI
#print axioms record_layout_length
#print axioms record_layout_bounds
#print axioms record_layout_exact
#print axioms recordBlockOK
#print axioms rawLiteral_from_litAt
#print axioms rawLiteral_name_unique
#print axioms litAt_sign_inv
#print axioms seg_literalI
#print axioms rawLiteral_mono
#print axioms seg_sign_invI
#print axioms record_rawHit_exactI
#print axioms unitBlockOKI
#print axioms fullToken_at_rowI
#print axioms fullToken_uniqueI
#print axioms fullToken_totalI
#print axioms emitted_rawCodeI
#print axioms rawCode_uniqueI
#print axioms litAt_code_boundI
#print axioms segAt_code_boundI
#print axioms recAt_code_boundI
#print axioms fullToken_boundI
#print axioms fullToken_from_bitsI
#print axioms rowToken_from_raw_bitsI
#print axioms physical_record_codeI
#print axioms physical_raw_clause_satI

end PaperI.PrefixTokens
