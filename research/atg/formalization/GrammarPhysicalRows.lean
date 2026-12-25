import GrammarWholeFormula

/-! Physical offsets in the full actual raw grammar code. -/
namespace ATG.GrammarPhysicalRows
open ATG.TwoSorted ATG.GrammarCYK ATG.CanonicalStrings ATG.GrammarRecords ATG.GrammarRecordCheck ATG.GrammarField
open ATG.GrammarPackedFields ATG.GrammarWholeFormula
open ATG.NonstandardStrings

def physical (G : List Bool) (q w r : Nat) :=
  (G.drop (start q w r)).take (stride w)

theorem slice_pval (G : List Bool) (p len o w : Nat) (h : o+w≤len) :
    pval ((G.drop p).take len) o w = pval G (p+o) w := by
  unfold pval
  rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega : w≤len-o),List.drop_drop]

theorem slice_bit (G : List Bool) (p len o : Nat) (h : o<len) :
    rawBit o ((G.drop p).take len) ↔ rawBit (p+o) G := by
  unfold rawBit
  rw [List.getElem?_take_of_lt h,List.getElem?_drop]

theorem slice_digit (G : List Bool) (p len o : Nat) (h : o<len) :
    ((G.drop p).take len)[o]?.getD false = G[p+o]?.getD false := by
  rw [List.getElem?_take_of_lt h,List.getElem?_drop]

theorem physical_length {q w m e r : Nat} {G : List Bool}
    (h : HeaderLocal q w m e G) (hr : r<m) :
    (physical G q w r).length=stride w := by
  have hl := h.2.2.1
  have hm : (r+1)*stride w≤m*stride w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hm
  unfold physical
  rw [List.length_take,List.length_drop,Nat.min_eq_left]
  unfold start at *
  omega

theorem physical_value (G : List Bool) (q w r f : Nat) (hf : f<3) :
    pval (physical G q w r) (1+f*w) w = pval G (offset q w r f) w := by
  unfold physical offset
  rw [slice_pval _ _ _ _ _ (by
    unfold stride
    have h := Nat.mul_le_mul_right w (show f≤2 by omega)
    omega)]
  congr 1
  omega

theorem row_sound {q m e r : Nat} {G D : List Bool}
    (h : HeaderLocal q (width q) m e G) (hr : r<m)
    (hrow : RecordLocal q (width q) e r G D) :
    ∃ R : Rule, decodeRule q (physical G q (width q) r)=some R ∧
      (e=1 → noStartRhs R=true) := by
  obtain ⟨a,ha,b,hb,c,hc,ha',hA,hB,hC,htag⟩ := hrow
  have hAo := hA.correct
  have hBo := hB.correct
  have hCo := hC.correct
  let W := physical G q (width q) r
  have hl : W.length=ruleWidth q := physical_length h hr
  have h1 : 1+width q≤W.length := by rw [hl]; unfold ruleWidth; omega
  have h2 : 1+width q+width q≤W.length := by rw [hl]; unfold ruleWidth; omega
  have h3 : 1+2*width q+width q≤W.length := by rw [hl]; unfold ruleWidth; omega
  have hA' : pval W 1 (width q)=a := by
    simpa [W] using (physical_value G q (width q) r 0 (by omega)).trans hAo.2.1
  have hB' : pval W (1+width q) (width q)=b := by
    simpa [W] using (physical_value G q (width q) r 1 (by omega)).trans hBo.2.1
  have hC' : pval W (1+2*width q) (width q)=c :=
    (physical_value G q (width q) r 2 (by omega)).trans hCo.2.1
  have htag' : rawBit 0 W ↔ rawBit (start q (width q) r) G := by
    unfold W physical
    simpa using slice_bit G (start q (width q) r) (stride (width q)) 0 (by unfold stride; omega)
  have hlast : rawBit (1+3*width q) W ↔ rawBit (start q (width q) r+1+3*width q) G := by
    unfold W physical
    simpa [Nat.add_assoc] using slice_bit G (start q (width q) r) (stride (width q)) (1+3*width q)
      (by unfold stride; omega)
  rw [← htag',← hlast] at htag
  rcases htag with ⟨ht,hb',hc',htail,he⟩|⟨ht,rfl,rfl⟩
  · refine ⟨.binary a b c,(decodeRule_certificate _ _ _).mpr ?_,?_⟩
    · exact ⟨hl,ht,ha',hb',hc',
        (fieldCertificate_correct _ _ _ _ _).mpr ⟨h1,hA',ha⟩,
        (fieldCertificate_correct _ _ _ _ _).mpr ⟨h2,hB',hb⟩,
        (fieldCertificate_correct _ _ _ _ _).mpr ⟨h3,hC',hc⟩,htail⟩
    · intro hE
      rcases he with he|he
      · omega
      · simpa [noStartRhs] using he
  · refine ⟨.terminal a (W[1+3*width q]?.getD false),
      (decodeRule_certificate _ _ _).mpr ?_,fun _=>rfl⟩
    exact ⟨hl,ht,ha',(fieldCertificate_correct _ _ _ _ _).mpr ⟨h1,hA',ha⟩,
      (fieldCertificate_correct _ _ _ _ _).mpr ⟨h2,hB',hb⟩,
      (fieldCertificate_correct _ _ _ _ _).mpr ⟨h3,hC',hc⟩,rfl⟩

/-- A checked sequence of complete indexed records decodes to a genuine
ordinary rule list, preserving each local rule property. -/
theorem decodeRows_of_indexed (q m : Nat) (body : List Bool) (P : Rule→Prop)
    (hl : body.length=m*ruleWidth q)
    (hr : ∀ r<m, ∃ R, decodeRule q ((body.drop (r*ruleWidth q)).take (ruleWidth q))=some R ∧ P R) :
    ∃ rs, decodeRows q m body=some rs ∧ ∀ R∈rs,P R := by
  induction m generalizing body with
  | zero =>
    have hb : body=[] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst body
    exact ⟨[],rfl,by simp⟩
  | succ m ih =>
    obtain ⟨R,hR,hPR⟩ := hr 0 (by omega)
    have hR' : decodeRule q (body.take (ruleWidth q))=some R := by simpa using hR
    have hlen : (body.drop (ruleWidth q)).length=m*ruleWidth q := by
      rw [List.length_drop,hl,Nat.succ_mul]
      omega
    have hh (j : Nat) (hj : j<m) :
        ∃ S, decodeRule q (((body.drop (ruleWidth q)).drop (j*ruleWidth q)).take (ruleWidth q))=some S ∧ P S := by
      obtain ⟨S,hS,hPS⟩ := hr (j+1) (by omega)
      rw [List.drop_drop]
      rw [Nat.succ_mul] at hS
      exact ⟨S,by simpa [Nat.add_comm] using hS,hPS⟩
    obtain ⟨rs,hRs,hP⟩ := ih (body.drop (ruleWidth q)) hlen hh
    refine ⟨R::rs,?_ ,?_⟩
    · simp [decodeRows,hR',hRs]
    · intro S hS
      rcases List.mem_cons.mp hS with rfl|hS
      · exact hPR
      · exact hP S hS

theorem header_split {q w m e : Nat} {G : List Bool} (h : HeaderLocal q w m e G) :
    ∃ body : List Bool, body.length=m*stride w ∧
      G=List.replicate q true++[false,decide (e=1)]++body++[true] := by
  obtain ⟨hq,he,hl,hones,hdel,hflag,hm⟩ := h
  have hqle : q≤G.length := by unfold start at hl; omega
  have hprefix : G.take q=List.replicate q true := by
    apply List.ext_getElem
    · simp [List.length_take,Nat.min_eq_left hqle]
    · intro i hi hj
      have hit : i<q := by simpa using hj
      have hbit := hones i hit
      unfold rawBit at hbit
      have hget : (G.take q)[i]?=some true := by
        rw [List.getElem?_take_of_lt hit,List.getElem?_eq_getElem (by omega : i<G.length)]
        simp only [List.getElem?_eq_getElem (by omega : i<G.length),Option.getD_some] at hbit
        rw [hbit]
      have hg := List.getElem?_eq_getElem hi
      rw [hget] at hg
      exact (Option.some.inj hg).symm.trans (by simp)
  let tail := G.drop q
  have htail : tail.length=2+m*stride w+1 := by
    dsimp [tail]
    rw [List.length_drop,hl]
    unfold start
    omega
  have h0 : tail[0]?=some false := by
    dsimp [tail]
    rw [List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem (by unfold start at hl; omega)]
    unfold rawBit at hdel
    simp only [List.getElem?_eq_getElem (by unfold start at hl; omega : q<G.length),Option.getD_some] at hdel
    cases hb : G[q]'(by unfold start at hl; omega) <;> simp_all
  have h1 : tail[1]?=some (decide (e=1)) := by
    dsimp [tail]
    rw [List.getElem?_drop,List.getElem?_eq_getElem (by unfold start at hl; omega)]
    unfold rawBit at hflag
    simp only [List.getElem?_eq_getElem (by unfold start at hl; omega : q+1<G.length),Option.getD_some] at hflag
    by_cases he' : e=1
    · have hh := hflag.mpr he'
      simp [hh,he']
    · have hh : G[q+1]'(by unfold start at hl; omega)=false := by
        cases hb : G[q+1]'(by unfold start at hl; omega) <;> simp_all
      simp [hh,he']
  have hlast : tail.getLast?=some true := by
    rw [List.getLast?_eq_getElem?,htail]
    have heq : 2+m*stride w+1-1=2+m*stride w := by omega
    rw [heq]
    dsimp [tail]
    rw [List.getElem?_drop]
    have hidx : q+(2+m*stride w)=start q w m := by unfold start; omega
    rw [hidx,List.getElem?_eq_getElem (by omega : start q w m<G.length)]
    unfold rawBit at hm
    simp only [List.getElem?_eq_getElem (by omega : start q w m<G.length),Option.getD_some] at hm
    simp [hm]
  have split (L : List Bool) (h0 : L[0]?=some false)
      (h1 : L[1]?=some (decide (e=1))) :
      ∃ B : List Bool, L=false::(decide (e=1))::B := by
    cases L with
    | nil => simp at h0
    | cons b xs =>
      cases xs with
      | nil => simp at h1
      | cons c B =>
        simp at h0 h1
        exact ⟨B,by rw [h0,h1]⟩
  obtain ⟨B,hB⟩ := split tail h0 h1
  have hBlen : B.length=m*stride w+1 := by
    rw [hB] at htail
    simp at htail
    omega
  have hBlast : B.getLast?=some true := by
    rw [hB] at hlast
    cases B with
    | nil => simp at hBlen
    | cons d ds => simpa using hlast
  let body := B.dropLast
  have hbody : body.length=m*stride w := by
    dsimp [body]; rw [List.length_dropLast,hBlen]; omega
  have hBeq : B=body++[true] := (List.dropLast_append_getLast? true (by rw [hBlast]; simp)).symm
  refine ⟨body,hbody,?_⟩
  calc G=G.take q++tail := (List.take_append_drop _ _).symm
    _=List.replicate q true++tail := by rw [hprefix]
    _=List.replicate q true++[false,(decide (e=1))]++body++[true] := by rw [hB,hBeq]; simp [List.append_assoc]

theorem physical_body {q w m e r : Nat} {G body : List Bool}
    (hl : body.length=m*stride w) (hG : G=List.replicate q true++[false,(decide (e=1))]++body++[true])
    (hr : r<m) :
    physical G q w r=(body.drop (r*stride w)).take (stride w) := by
  have hp : (List.replicate q true++[false,(decide (e=1))]).length=q+2 := by simp
  have hm : (r+1)*stride w≤m*stride w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hm
  unfold physical start
  rw [hG,List.append_assoc (List.replicate q true++[false,(decide (e=1))]) body [true]]
  rw [List.drop_append]
  rw [List.drop_of_length_le (by omega : (List.replicate q true++[false,decide (e=1)]).length≤q+2+r*stride w)]
  simp only [List.nil_append]
  rw [hp,show q+2+r*stride w-(q+2)=r*stride w by omega]
  rw [List.drop_append_of_le_length (by omega : r*stride w≤body.length)]
  rw [List.take_append_of_le_length]
  rw [List.length_drop]
  omega

theorem whole_sound {q m e : Nat} {G D : List Bool}
    (h : Eval ATG.NonstandardStrings.stdModel (ATG.GrammarWholeFormula.numEnv q (width q) m e) (ATG.GrammarPackedFields.strEnv G D) grammarMatrix) :
    ∃ rs, decodeGrammar G=some (q,(decide (e=1)),rs) := by
  obtain ⟨hh,hr⟩ := (grammarMatrix_standard _ _ _ _ _ _).mp h
  obtain ⟨body,hbody,hG⟩ := header_split hh
  have hrows (r : Nat) (hR : r<m) : ∃ R,
      decodeRule q ((body.drop (r*ruleWidth q)).take (ruleWidth q))=some R ∧
      (e=1 → noStartRhs R=true) := by
    obtain ⟨R,hR',hP⟩ := row_sound hh hR (hr r hR)
    rw [physical_body hbody hG hR] at hR'
    exact ⟨R,hR',hP⟩
  obtain ⟨rs,hRs,hP⟩ := decodeRows_of_indexed q m body (fun R=>e=1 → noStartRhs R=true) hbody hrows
  have hrows' := (ATG.GrammarListCheck.decodeRows_iff _ _ _ _).mp hRs
  refine ⟨rs,(ATG.GrammarListCheck.decodeGrammar_certificate G q ((decide (e=1))) rs).mpr ?_⟩
  refine ⟨hh.1,body,by simpa [List.append_assoc] using hG,hrows'.2,?_⟩
  intro he
  rw [List.all_eq_true]
  intro R hR
  exact hP R hR (of_decide_eq_true he)

theorem rows_indexed {q : Nat} {body : List Bool} {rs : List Rule}
    (h : ATG.GrammarListCheck.RowsLocal q body rs) :
    ∀ i<rs.length, ∃ R∈rs, decodeRule q ((body.drop (i*ruleWidth q)).take (ruleWidth q))=some R := by
  induction rs generalizing body with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hh,ht⟩ := h
    intro i hi
    cases i with
    | zero =>
      exact ⟨r,by simp,by simpa using (decodeRule_certificate _ _ _).mpr hh⟩
    | succ i =>
      obtain ⟨R,hR,hdec⟩ := ih ht i (by simpa using hi)
      rw [List.drop_drop] at hdec
      exact ⟨R,List.mem_cons_of_mem _ hR,by simpa [Nat.succ_mul,Nat.add_comm] using hdec⟩

theorem row_complete {q m e r : Nat} {G : List Bool} {R : Rule}
    (h : HeaderLocal q (width q) m e G) (hr : r<m)
    (hdec : decodeRule q (physical G q (width q) r)=some R)
    (he : e=1 → noStartRhs R=true) :
    RecordLocal q (width q) e r G (packedTable q (width q) G) := by
  let w := width q
  let W := physical G q w r
  have hcert := (decodeRule_certificate q W R).mp hdec
  have hlen := physical_length h hr
  have hbound (f : Nat) (hf : f<3) : offset q w r f+w≤G.length := by
    have hl := h.2.2.1
    have hm := Nat.mul_le_mul_right (stride w) (show r+1≤m by omega)
    rw [Nat.succ_mul] at hm
    have hf' := Nat.mul_le_mul_right w (show f≤2 by omega)
    change G.length=start q w m+1 at hl
    unfold offset start stride at *
    omega
  have hfield (f v : Nat) (hf : f<3) (hv : FieldCertificate q w (1+f*w) v W) :
      v≤q ∧ PackedLocal q w (offset q w r f) v G (packedTable q w G) := by
    obtain ⟨_,hh,hv'⟩ := (fieldCertificate_correct _ _ _ _ _).mp hv
    have hh' := (physical_value G q w r f hf).symm.trans hh
    exact ⟨hv',packedTable_valid (hbound f hf) hh' hv'⟩
  have htag : rawBit 0 W ↔ rawBit (start q w r) G := by
    unfold W physical
    simpa using slice_bit G (start q w r) (stride w) 0 (by unfold stride; omega)
  have hlast : rawBit (1+3*w) W ↔ rawBit (start q w r+1+3*w) G := by
    unfold W physical
    simpa [Nat.add_assoc] using slice_bit G (start q w r) (stride w) (1+3*w)
      (by unfold stride; omega)
  have heq : e=0 ∨ e=1 := by have := h.2.1; omega
  cases R with
  | terminal a t =>
    obtain ⟨hl,ht,ha,hA,hB,hC,hT⟩ := hcert
    obtain ⟨ha',hA'⟩ := hfield 0 a (by omega) (by simpa using hA)
    obtain ⟨hb',hB'⟩ := hfield 1 0 (by omega) (by simpa using hB)
    obtain ⟨hc',hC'⟩ := hfield 2 0 (by omega) hC
    exact ⟨a,ha',0,hb',0,hc',ha,hA',hB',hC',Or.inr ⟨fun hb=>ht (htag.mpr hb),rfl,rfl⟩⟩
  | binary a b c =>
    obtain ⟨hl,ht,ha,hb,hc,hA,hB,hC,hT⟩ := hcert
    obtain ⟨ha',hA'⟩ := hfield 0 a (by omega) (by simpa using hA)
    obtain ⟨hb',hB'⟩ := hfield 1 b (by omega) (by simpa using hB)
    obtain ⟨hc',hC'⟩ := hfield 2 c (by omega) hC
    refine ⟨a,ha',b,hb',c,hc',ha,hA',hB',hC',Or.inl ⟨htag.mp ht,hb,hc,
      fun hT'=>hT (hlast.mpr hT'),?_⟩⟩
    rcases heq with he0|he1
    · exact Or.inl he0
    · exact Or.inr (by simpa [noStartRhs] using he he1)

theorem whole_complete {q e : Nat} {G : List Bool} {rs : List Rule}
    (hd : decodeGrammar G=some (q,decide (e=1),rs))
    (hh : HeaderLocal q (width q) rs.length e G) :
    Eval stdModel (ATG.GrammarWholeFormula.numEnv q (width q) rs.length e)
      (ATG.GrammarPackedFields.strEnv G (packedTable q (width q) G)) grammarMatrix := by
  obtain ⟨hq,body,hG,hrows,hno⟩ := (ATG.GrammarListCheck.decodeGrammar_certificate _ _ _ _).mp hd
  have hl := ATG.GrammarListCheck.rowsLocal_length _ _ _ hrows
  apply (grammarMatrix_standard _ _ _ _ _ _).mpr
  refine ⟨hh,fun r hr=>?_⟩
  obtain ⟨R,hR,hdec⟩ := rows_indexed hrows r hr
  have hG' : G=List.replicate q true++[false,decide (e=1)]++body++[true] := by
    simpa [List.append_assoc] using hG
  apply row_complete hh hr
  · rw [physical_body hl hG' hr]
    exact hdec
  · intro he
    have htrue : decide (e=1)=true := by simp [he]
    exact (List.all_eq_true.mp (hno htrue)) R hR

theorem header_of_decode {q e : Nat} {rs : List Rule} {G : List Bool}
    (he : e≤1) (hd : decodeGrammar G=some (q,decide (e=1),rs)) :
    HeaderLocal q (width q) rs.length e G := by
  obtain ⟨hq,body,hG,hrows,hno⟩ :=
    (ATG.GrammarListCheck.decodeGrammar_certificate _ _ _ _).mp hd
  have hb := ATG.GrammarListCheck.rowsLocal_length _ _ _ hrows
  have hg : G=List.replicate q true++[false,decide (e=1)]++body++[true] := by
    simpa [List.append_assoc] using hG
  refine ⟨hq,he,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [hg]
    simp [List.length_append,hb,start,stride,ruleWidth]
    omega
  · intro i hi
    unfold rawBit
    rw [hg,List.append_assoc,List.append_assoc,List.getElem?_append_left (by simp [hi])]
    simp [List.getElem?_replicate,hi]
  · unfold rawBit
    rw [hg,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp
  · unfold rawBit
    rw [hg,List.append_assoc,List.append_assoc,List.getElem?_append_right (by simp)]
    simp
  · unfold rawBit
    rw [hg,List.getElem?_append_right]
    · have hb' : (List.replicate q true++[false,decide (e=1)]++body).length=start q (width q) rs.length := by
        simp [hb,start,stride,ruleWidth]
        omega
      rw [hb']
      simp
    · simp [hb,start,stride,ruleWidth]
      omega

theorem whole_decoder_equivalence (G : List Bool) (q e : Nat) (he : e≤1) :
    (∃ m : Nat, ∃ D : List Bool, Canon D ∧ D.length≤ idx G.length (width q) q+1 ∧
      Eval stdModel (ATG.GrammarWholeFormula.numEnv q (width q) m e)
        (ATG.GrammarPackedFields.strEnv G D) grammarMatrix) ↔
      ∃ rs,decodeGrammar G=some (q,decide (e=1),rs) := by
  constructor
  · rintro ⟨m,D,_,_,h⟩
    exact whole_sound h
  · rintro ⟨rs,hd⟩
    exact ⟨rs.length,packedTable q (width q) G,trim_canon _,packedTable_length _ _ _,
      whole_complete hd (header_of_decode he hd)⟩

/-- The full old-language bounded validator includes an actual width
certificate W at string 2. Numeric slots q,w,m,e,z=0,1,2,3,4. -/
def fullGrammarMatrix : Formula :=
  .and (subBound (ATG.GrammarWholeFormula.args (.var 0) (.var 1) (.var 4) (.var 4))
      (fun _=>2) ATG.GrammarWidth.widthMatrix)
    (subBound (ATG.GrammarWholeFormula.args (.var 0) (.var 1) (.var 2) (.var 3))
      (fun i=>if i=0 then 0 else 1) grammarMatrix)

def fullN (q w m e z : Nat) : NEnv stdModel :=
  fun i=>if i=0 then q else if i=1 then w else if i=2 then m else if i=3 then e else z
def fullS (D G W : List Bool) : SEnv stdModel :=
  fun i=>if i=0 then D else if i=1 then G else W

theorem fullGrammarMatrix_standard (q w m e z : Nat) (D G W : List Bool) :
    Eval stdModel (fullN q w m e z) (fullS D G W) fullGrammarMatrix ↔
    ATG.GrammarWidth.WidthLocal q w z W ∧ HeaderLocal q w m e G ∧
      ∀ r<m,RecordLocal q w e r G D := by
  simp only [fullGrammarMatrix,Eval,eval_subBound]
  have hn1 : subNEnv stdModel (fullN q w m e z) (fullS D G W)
      (ATG.GrammarWholeFormula.args (.var 0) (.var 1) (.var 4) (.var 4)) =
      ATG.GrammarWidth.numEnv q w z := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      simp [subNEnv,ATG.GrammarWholeFormula.args,fullN,ATG.GrammarWidth.numEnv,evalTerm,h0,h1,h2]
  have hn2 : subNEnv stdModel (fullN q w m e z) (fullS D G W)
      (ATG.GrammarWholeFormula.args (.var 0) (.var 1) (.var 2) (.var 3)) =
      ATG.GrammarWholeFormula.numEnv q w m e := by
    funext i
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;>
      simp [subNEnv,ATG.GrammarWholeFormula.args,fullN,ATG.GrammarWholeFormula.numEnv,evalTerm,h0,h1,h2]
  have hs1 : subSEnv stdModel (fullS D G W) (fun _=>2)=(fun _=>W) := rfl
  have hs2 : subSEnv stdModel (fullS D G W) (fun i=>if i=0 then 0 else 1) =
      ATG.GrammarPackedFields.strEnv G D := by
    funext i; by_cases h : i=0 <;> simp [subSEnv,fullS,ATG.GrammarPackedFields.strEnv,h,Function.comp_def]
  rw [hn1,hn2,hs1,hs2,ATG.GrammarWidth.widthMatrix_standard,grammarMatrix_standard]

theorem fullGrammarMatrix_sound {q w m e z : Nat} {D G W : List Bool}
    (h : Eval stdModel (fullN q w m e z) (fullS D G W) fullGrammarMatrix) :
    ∃ rs,decodeGrammar G=some (q,decide (e=1),rs) := by
  obtain ⟨hw,hh,hr⟩ := (fullGrammarMatrix_standard _ _ _ _ _ _ _ _).mp h
  have he := hw.correct
  rw [he.2.1] at hh hr
  exact whole_sound ((grammarMatrix_standard _ _ _ _ _ _).mpr ⟨hh,hr⟩)

theorem fullGrammarMatrix_complete {G : List Bool} {q e : Nat} {rs : List Rule}
    (he : e≤1) (hd : decodeGrammar G=some (q,decide (e=1),rs)) :
    ∃ w m z : Nat, ∃ D W : List Bool, Canon D ∧ Canon W ∧
      D.length≤ idx G.length w q+1 ∧ W.length≤(w+1)*(2*q+1) ∧
      Eval stdModel (fullN q w m e z) (fullS D G W) fullGrammarMatrix := by
  have hq := (ATG.GrammarLowerStandard.decodeGrammar_valid _ _ _ _ hd).1
  refine ⟨width q,rs.length,2^(width q),packedTable q (width q) G,
    ATG.GrammarWidth.widthTable q (width q),trim_canon _,trim_canon _,
    packedTable_length _ _ _,ATG.GrammarWidth.widthTable_length _ _,?_⟩
  apply (fullGrammarMatrix_standard _ _ _ _ _ _ _ _).mpr
  exact ⟨ATG.GrammarWidth.widthTable_valid q hq,
    (grammarMatrix_standard _ _ _ _ _ _).mp (whole_complete hd (header_of_decode he hd))⟩

#print axioms fullGrammarMatrix_complete
#print axioms fullGrammarMatrix_standard
#print axioms fullGrammarMatrix_sound
#print axioms header_of_decode
#print axioms whole_decoder_equivalence
#print axioms rows_indexed
#print axioms row_complete
#print axioms whole_complete
#print axioms header_split
#print axioms physical_body
#print axioms whole_sound
#print axioms slice_pval
#print axioms slice_bit
#print axioms slice_digit
#print axioms physical_length
#print axioms physical_value
#print axioms row_sound
#print axioms decodeRows_of_indexed
end ATG.GrammarPhysicalRows
