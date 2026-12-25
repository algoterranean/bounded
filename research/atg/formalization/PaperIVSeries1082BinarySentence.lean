import PaperIVSeries1082BinaryCut

namespace ATG.PaperIVSeries1082
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PaperIHorizonCut1072 ATG.PaperIHorizonCanonical1072 ATG.StandardV0 Filter
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1081.Literal
open PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 3000000

def guardF : Formula := (PaperI.NativeFormula.and (eq (len 0) (succ (free 0))) (bit (free 0) 0)) 0

theorem guard_exact (l : Nat) (X : List Bool) :
    Eval listModel (fun _=>l) (fun _=>X) guardF ↔ X.length=l+1 ∧ bitAt X l := Iff.rfl

def candS3 {M : Model} (E X W : M.Str) : SEnv M :=
  fun j=>if j=0 then W else if j=1 then E else X

def refS2 {M : Model} (X R : M.Str) : SEnv M :=
  fun j=>if j=0 then R else X

def refBoundBinary (R : Formula) : Formula :=
  subBound (fun j=>.var (if j=0 then 2 else if j=1 then 1 else 0))
    (fun j=>if j=0 then 1 else 2) R

def candidateBoundBinary : Formula :=
  subBound (fun j=>.var (if j=0 then 3 else if j=1 then 2 else 0))
    (fun j=>if j=0 then 0 else if j=1 then 3 else 2) binTraceF

/-- Literal sentence with the only still-parametric component being
the bounded reference checker R, which receives l,t,b as numbers and
reference witness/marked binary input as its two free strings. -/
def totalBinarySentence (R : Formula) : FullFormula :=
  .someN <| .someS <| .and (.bounded validBound) <|
    .allN <| .allS <| .implies
      (.bounded guardF) (.someN <| .someN <| .someS <| .someS <|
        .and (.bounded (refBoundBinary R)) (.bounded candidateBoundBinary))

theorem totalBinary_semantics (R : Formula) (M : Model) (N : NEnv M) (S : SEnv M) :
    Holds M N S (totalBinarySentence R) ↔
      ∃ q : M.Num,∃ E : M.Str,
        Eval M (fun _=>q) (fun _=>E) validF ∧
        ∀ l : M.Num,∀ X : M.Str,Eval M (push l (push q N)) (push X (push E S)) guardF →
          ∃ t b : M.Num,∃ Y W : M.Str,
            Eval M (refN l t b) (refS2 X Y) R ∧
            Eval M (candN q l b) (candS3 E X W) binTraceF := by
  simp only [totalBinarySentence,Holds,validBound,refBoundBinary,candidateBoundBinary,eval_subBound]
  apply exists_congr
  intro q
  apply exists_congr
  intro E
  apply and_congr Iff.rfl
  apply forall_congr'
  intro l
  apply forall_congr'
  intro X
  apply imp_congr_right
  intro _
  apply exists_congr
  intro t
  apply exists_congr
  intro b
  apply exists_congr
  intro Y
  apply exists_congr
  intro W
  have hRN : subNEnv M (push b (push t (push l (push q N)))) (push W (push Y (push X (push E S))))
      (fun j=>.var (if j=0 then 2 else if j=1 then 1 else 0))=refN l t b := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · simp [subNEnv,refN,h0,h1,evalTerm,push]
  have hRS : subSEnv M (push W (push Y (push X (push E S))))
      (fun j=>if j=0 then 1 else 2)=refS2 X Y := by
    funext j
    by_cases h:j=0
    · subst j;rfl
    · simp [subSEnv,refS2,h,push,Function.comp_def]
  have hCN : subNEnv M (push b (push t (push l (push q N)))) (push W (push Y (push X (push E S))))
      (fun j=>.var (if j=0 then 3 else if j=1 then 2 else 0))=candN q l b := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · simp [subNEnv,candN,h0,h1,evalTerm,push]
  have hCS : subSEnv M (push W (push Y (push X (push E S))))
      (fun j=>if j=0 then 0 else if j=1 then 3 else 2)=candS3 E X W := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · simp [subSEnv,candS3,h0,h1,push,Function.comp_def]
  rw [hRN,hRS,hCN,hCS]

/-- Standard reference condition: all accepted literal reference
witnesses yield the actual ultra-Liouville target bit. This is a named
remaining obligation on the not-yet-built bounded binary R. -/
def BinaryRefSound (R : Formula) : Prop :=
  ∀ l t b : Nat,∀ X Y : List Bool,
    X.length=l+1 → bitAt X l →
    Eval listModel (refN (M:=listModel) l t b) (refS2 (M:=listModel) X Y) R →
    b=checkerBit (binPrefix X l)

/-- Cut-coordinate reference condition: every actual marked binary input
family whose length is retained has actual reference witnesses with
retained lengths and number parameters, and accepted local records with
the actual target bit. This is not inferred from C1079 abstract rows. -/
def BinaryRefComplete (R : Formula) : Prop :=
  ∀ (X : Nat→List Bool) (l : Nat→Nat), RN ultraBase l →
    (∀ᶠ i in (U:Filter Nat),(X i).length=l i+1 ∧ bitAt (X i) (l i)) →
    ∃ (t : Nat→Nat) (Y : Nat→List Bool), RN ultraBase t ∧
      RN ultraBase (fun i=>(Y i).length) ∧ (∀ i,Canon (Y i)) ∧
      ∀ᶠ i in (U:Filter Nat),
        Eval listModel (refN (M:=listModel) (l i) (t i) (checkerBit (binPrefix (X i) (l i))))
          (refS2 (M:=listModel) (X i) (Y i)) R

theorem standard_not_binary_total (R : Formula) (hR : BinaryRefSound R)
    (N : NEnv stdCanonical) (S : SEnv stdCanonical) :
    ¬Holds stdCanonical N S (totalBinarySentence R) := by
  intro h
  obtain ⟨q,E,hv,hall⟩:=(totalBinary_semantics _ _ _ _).mp h
  apply executable_standard_no_rep (leftMatrix q E.val) (bulkMatrix q E.val) (rightMatrix q E.val)
  intro n
  let l:=Nat.size n
  let X:=PaperI.Native.mark (msbWord l n)
  have hXc:=marked_canon (msbWord l n)
  let x : stdCanonical.Str := ⟨X,hXc⟩
  have hx : X.length=l+1:=by simp [X,PaperI.Native.mark,msbWord_length]
  have hm : bitAt X l:=by simp [X,PaperI.Native.mark,bitAt,msbWord_length,List.getD_eq_getElem?_getD]
  obtain ⟨t,b,Y,W,hr,hc⟩:=hall l x (by
    apply (std_absoluteness _ _ _).mpr
    exact ⟨hx,hm⟩)
  have hr' : Eval listModel (refN (M:=listModel) l t b) (refS2 (M:=listModel) X Y.val) R := by
    have h:= (std_absoluteness _ _ _).mp hr
    have heN : stdInclusion.nImage (refN (M:=stdCanonical) l t b)=refN (M:=listModel) l t b := rfl
    have heS : stdInclusion.sImage (refS2 (M:=stdCanonical) x Y)=refS2 (M:=listModel) X Y.val := by
      funext j
      by_cases h:j=0 <;> simp [stdInclusion,InitialEmbedding.sImage,refS2,h,x]
    rw [heN,heS] at h
    exact h
  have hR' := hR l t b X Y.val hx hm hr' 
  have hC' := literal_binary_candidate_sound q l b E.val X W.val ((std_absoluteness _ _ _).mp hc)
  rw [hR',show binPrefix X l=n from marked_msbWord_decode _ _ (Nat.lt_size_self _)] at hC'
  exact hC'

theorem ref_cut_coords (R : Formula) (hR : BinaryRefComplete R)
    (X : Nat→List Bool) (l : Nat→Nat) (hl:RN ultraBase l)
    (hX:RN ultraBase (fun i=>(X i).length)) (hc:∀ i,Canon (X i))
    (hvalid:∀ᶠ i in (U:Filter Nat),(X i).length=l i+1 ∧ bitAt (X i) (l i)) :
    ∃ t : Num ultraBase,∃ Y : CWord ultraBase,
      Eval (canonical ultraBase)
        (refN (M:=canonical ultraBase) (mkNum l hl) t (Bnum (xSeq X l)))
        (refS2 (M:=canonical ultraBase) (mkCW X hX hc) Y) R := by
  obtain ⟨t,Y,ht,hY,hYc,hEval⟩:=hR X l hl hvalid
  let nf := fun j=>if j=0 then l else if j=1 then t else bSeq (xSeq X l)
  let sf := fun j=>if j=0 then Y else X
  have hn : ∀ j,RN ultraBase (nf j) := by
    intro j;unfold nf
    split
    · exact hl
    · split
      · exact ht
      · exact b_retained _
  have hs:∀ j,RN ultraBase (fun i=>(sf j i).length) := by
    intro j;unfold sf
    split
    · exact hY
    · exact hX
  have hcan : ∀ j i,Canon (sf j i) := by
    intro j i;unfold sf
    split
    · exact hYc i
    · exact hc i
  have hEval' : ∀ᶠ i in (U:Filter Nat), Eval listModel (fun j=>nf j i) (fun j=>sf j i) R :=
    hEval.mono fun i hi=>by
      have heN : (fun j=>nf j i)=refN (M:=listModel) (l i) (t i) (checkerBit (binPrefix (X i) (l i))) := by
        funext j
        by_cases h0:j=0
        · subst j;rfl
        · by_cases h1:j=1
          · subst j;rfl
          · simp [nf,refN,h0,h1,bSeq,xSeq]
      have heS : (fun j=>sf j i)=refS2 (M:=listModel) (X i) (Y i) := by
        funext j
        by_cases h:j=0 <;> simp [sf,refS2,h]
      rw [heN,heS]
      exact hi
  have he := (eval_mk_coord R nf sf hn hs hcan).mpr hEval' 
  refine ⟨mkNum t ht,mkCW Y hY hYc,?_⟩
  have heN : (fun j=>mkNum (nf j) (hn j))=
      refN (M:=canonical ultraBase) (mkNum l hl) (mkNum t ht) (Bnum (xSeq X l)) := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · simp only [nf,refN,h0,h1,if_false];rfl
  have heS : (fun j=>mkCW (sf j) (hs j) (hcan j))=
      refS2 (M:=canonical ultraBase) (mkCW X hX hc) (mkCW Y hY hYc) := by
    funext j
    by_cases h0:j=0
    · subst j;rfl
    · simp only [sf,refS2,h0,if_false]
  rw [heN,heS] at he
  exact he

/-- Conditional on the precise remaining reference-certificate
construction, all remaining cut-model and proof-soundness arguments
are literal. The binary index itself is never introduced as a number. -/
theorem cut_binary_total (R : Formula) (hR : BinaryRefComplete R)
    (N : NEnv (canonical ultraBase)) (S : SEnv (canonical ultraBase)) :
    Holds (canonical ultraBase) N S (totalBinarySentence R) := by
  apply (totalBinary_semantics _ _ _ _).mpr
  refine ⟨Q,Ecode,code_valid_cut,?_⟩
  intro l X hguard
  obtain ⟨sr,hs,hcan⟩ := canonical_reps_at ultraBase (fun _=>X)
  let x := sr 0
  have hx : ofStrings x=X.val:=congrFun hs 0
  have hX : RN ultraBase (fun i=>(x i).length) := by
    change At ultraBase (Len (ofStrings x))
    rw [hx]
    exact X.property.2
  have hxc:∀ i,Canon (x i):=hcan 0
  have hXeq : mkCW x hX hxc=X :=Subtype.ext hx
  have hl:=nr_ret l
  have hlEq:mkNum (nr l) hl=l:=mk_num_rep l
  have hvalid : ∀ᶠ i in (U:Filter Nat),(x i).length=nr l i+1 ∧ bitAt (x i) (nr l i) := by
    have he := (eval_mk_coord guardF (fun _=>nr l) (fun _=>x)
      (fun _=>hl) (fun _=>hX) (fun _ i=>hxc i))
    rw [hlEq,hXeq] at he
    apply he.mp
    change (((canonical ultraBase).length X)=(canonical ultraBase).add l (canonical ultraBase).one ∧
      (canonical ultraBase).bit l X)
    exact hguard
  obtain ⟨t,Y,hY⟩:=ref_cut_coords R hR x (nr l) hl hX hxc hvalid
  have hW:=binary_candidate_cut_coords x (nr l) hl hX hxc hvalid
  rw [hlEq,hXeq] at hY hW
  exact ⟨t,Bnum (xSeq x (nr l)),Y,
    mkCW (binaryWSeq x (nr l)) (binary_candidate_retained x (nr l) hl) (fun _=>binary_candidate_canon _ _ _ _),hY,hW⟩

theorem binary_independence_TV0_of_reference (R : Formula)
    (hs : BinaryRefSound R) (hc : BinaryRefComplete R) :
    ¬Provable ATG.MonotoneTV0.TV0Axiom (.not (totalBinarySentence R)) ∧
    ¬Provable ATG.MonotoneTV0.TV0Axiom (totalBinarySentence R) := by
  constructor
  · apply countermodel_nonproof (canonical ultraBase) (canonical_TV0 ultraBase)
      (fun _=>(canonical ultraBase).zero) (fun _=>ATG.PaperIHorizonFinal1072.emptyCanonical ultraBase)
    exact fun h=>h (cut_binary_total R hc _ _)
  · exact countermodel_nonproof stdCanonical ATG.MonotoneTV0.std_satisfies_TV0
      (fun _=>stdCanonical.zero) (fun _=>ATG.PaperIHorizonFinal1072.stdMark [])
      (standard_not_binary_total R hs _ _)

theorem binary_independence_V0_of_reference (R : Formula)
    (hs : BinaryRefSound R) (hc : BinaryRefComplete R) :
    ¬Provable V0.Axiom (.not (totalBinarySentence R)) ∧
    ¬Provable V0.Axiom (totalBinarySentence R) := by
  constructor
  · apply countermodel_nonproof (canonical ultraBase) (canonical_V0 ultraBase)
      (fun _=>(canonical ultraBase).zero) (fun _=>ATG.PaperIHorizonFinal1072.emptyCanonical ultraBase)
    exact fun h=>h (cut_binary_total R hc _ _)
  · exact countermodel_nonproof stdCanonical ATG.StandardV0.std_satisfies_V0
      (fun _=>stdCanonical.zero) (fun _=>ATG.PaperIHorizonFinal1072.stdMark [])
      (standard_not_binary_total R hs _ _)

end
end ATG.PaperIVSeries1082
