import GrammarLowerStandard

/-! Literal bounded MSB field decoder. A small one-hot pval-value array
certifies the ordinary numerical value of a substring of the grammar code,
without a variable power term. The full record/header conjunction remains
separate. -/
namespace ATG.GrammarField
open ATG.TwoSorted ATG.GrammarRecords ATG.NonstandardStrings
open ATG.CanonicalStrings

def digit (b : Bool) : Nat := if b then 1 else 0

theorem value_snoc (r : List Bool) (b : Bool) :
    value (r++[b]) = 2*value r+digit b := by
  induction r with
  | nil => cases b <;> decide
  | cons a r ih =>
    simp only [List.cons_append,value,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,ih]
    rw [Nat.pow_succ]
    cases a <;> simp <;> omega

def pval (G : List Bool) (o : Nat) (t : Nat) := value ((G.drop o).take t)

theorem prefix_zero (G : List Bool) (o : Nat) : pval G o 0=0 := rfl

theorem prefix_step (G : List Bool) (o t : Nat) (h : o+t<G.length) :
    pval G o (t+1)=2*pval G o t+digit (G[o+t]?.getD false) := by
  unfold pval
  rw [List.take_succ]
  have ht : t<(G.drop o).length := by simp; omega
  rw [List.getElem?_eq_getElem ht]
  simp only [Option.toList_some]
  rw [value_snoc]
  have he : (G.drop o)[t]?=G[o+t]? := by rw [List.getElem?_drop]
  rw [List.getElem?_eq_getElem ht] at he
  rw [← he]
  rfl

theorem prefix_monotone (G : List Bool) (o w t : Nat) (hw : o+w≤G.length)
    (ht : t≤w) : pval G o t≤pval G o w := by
  induction w with
  | zero =>
    have ht0 : t=0 := by omega
    subst t
    exact Nat.le_refl _
  | succ w ih =>
    by_cases he : t=w+1
    · simp [he]
    · have hh := ih (by omega) (by omega)
      rw [prefix_step G o w (by omega)]
      omega

def addr (q t v : Nat) := t*(q+1)+v

def row (q t v : NTerm) : NTerm := .add (.mul t (.add q .one)) v

/-- q=0,w=1,o=2,v=3; C=0,G=1. Each pval row has exactly one bit,
checked by two bounded universal quantifiers and a bounded existential.
Every field pval is required to be at most q. -/
def fieldMatrix : Formula :=
  .and (.le (.add (.var 2) (.var 1)) (.length 1))
    (.and (.le (.var 3) (.var 0))
      (.and (.bit (row (.var 0) .zero .zero) 0)
        (.and (.bit (row (.var 0) (.var 1) (.var 3)) 0)
          (.and
            (.allLE (.var 1) (.someLE (.var 1) (.allLE (.var 2)
              (V0.iffB (.bit (row (.var 3) (.var 2) (.var 0)) 0)
                (.eq (.var 0) (.var 1))))))
            (.allLE (.var 1) (.implies (V0.lt (.var 0) (.var 2))
              (.allLE (.var 1) (.allLE (.var 2)
                (.implies (.and (.bit (row (.var 3) (.var 2) (.var 1)) 0)
                    (.bit (row (.var 3) (.add (.var 2) .one) (.var 0)) 0))
                  (.or
                    (.and (.bit (.add (.var 5) (.var 2)) 1)
                      (.eq (.var 0) (.add (.add (.var 1) (.var 1)) .one)))
                    (.and (.not (.bit (.add (.var 5) (.var 2)) 1))
                      (.eq (.var 0) (.add (.var 1) (.var 1))))))))))))))

def FieldLocal (q w o v : Nat) (G C : List Bool) : Prop :=
  o+w≤G.length ∧ v≤q ∧ rawBit (addr q 0 0) C ∧ rawBit (addr q w v) C ∧
  (∀ t≤w, ∃ x≤q, ∀ j≤q, rawBit (addr q t j) C ↔ j=x) ∧
  (∀ t<w, ∀ x≤q, ∀ y≤q, rawBit (addr q t x) C → rawBit (addr q (t+1) y) C →
    y=2*x+digit (G[o+t]?.getD false))

def numEnv (q w o v : Nat) : NEnv stdModel :=
  fun j=> if j=0 then q else if j=1 then w else if j=2 then o else v

def strEnv (G C : List Bool) : SEnv stdModel :=
  fun j=>if j=0 then C else G

theorem fieldMatrix_standard (q w o v : Nat) (G C : List Bool) :
    Eval stdModel (numEnv q w o v) (strEnv G C) fieldMatrix ↔ FieldLocal q w o v G C := by
  simp only [fieldMatrix,V0.lt,V0.iffB,Eval,row,evalTerm,stdModel,push,numEnv,strEnv,if_pos,
    Nat.one_ne_zero,if_false]
  unfold FieldLocal addr
  constructor
  · rintro ⟨h1,h2,h3,h4,hrow,hs⟩
    refine ⟨h1,h2,h3,h4,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,h⟩ := hrow t ht
      exact ⟨x,hx,fun j hj=>⟨(h j hj).1,(h j hj).2⟩⟩
    · intro t ht x hx y hy hh1 hh2
      have h := hs t (Nat.le_of_lt ht) (Nat.lt_iff_le_and_ne.mp ht) x hx y hy ⟨hh1,hh2⟩
      rcases h with ⟨hb,he⟩|⟨hb,he⟩
      · have hb' : G[o+t]?.getD false=true := hb
        simp [hb',digit]
        change y=x+x+1 at he
        omega
      · have hb' : G[o+t]?.getD false=false := by
          cases he' : G[o+t]?.getD false <;> simp_all [rawBit]
        simp [hb',digit]
        change y=x+x at he
        omega
  · rintro ⟨h1,h2,h3,h4,hrow,hs⟩
    refine ⟨h1,h2,h3,h4,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,h⟩ := hrow t ht
      exact ⟨x,hx,fun j hj=>⟨(h j hj).mp,(h j hj).mpr⟩⟩
    · intro t ht ht' x hx y hy h
      have he := hs t (Nat.lt_iff_le_and_ne.mpr ht') x hx y hy h.1 h.2
      cases hb : G[o+t]?.getD false
      · right
        refine ⟨by simp [rawBit,hb],?_⟩
        simp [hb,digit] at he
        change y=x+x
        omega
      · left
        refine ⟨by simp [rawBit,hb],?_⟩
        simp [hb,digit] at he
        change y=x+x+1
        omega

theorem FieldLocal.correct {q w o v : Nat} {G C : List Bool}
    (h : FieldLocal q w o v G C) :
    o+w≤G.length ∧ pval G o w=v ∧ v≤q := by
  obtain ⟨hl,hv,hz,he,hr,hs⟩ := h
  have hp : ∀ t≤w, pval G o t≤q ∧ rawBit (addr q t (pval G o t)) C := by
    intro t
    induction t with
    | zero => intro; simpa [prefix_zero] using (show 0≤q ∧ rawBit (addr q 0 0) C from ⟨by omega,hz⟩)
    | succ t ih =>
      intro ht
      obtain ⟨hx,hbit⟩ := ih (by omega)
      obtain ⟨y,hy,hrow⟩ := hr (t+1) ht
      have hybit := (hrow y hy).mpr rfl
      have heq := hs t (by omega) _ hx _ hy hbit hybit
      rw [← prefix_step G o t (by omega)] at heq
      rw [← heq]
      exact ⟨hy,hybit⟩
  obtain ⟨hf,hbit⟩ := hp w (Nat.le_refl _)
  obtain ⟨y,hy,hrow⟩ := hr w (Nat.le_refl _)
  have h1 := (hrow _ hf).mp hbit
  have h2 := (hrow v hv).mp he
  exact ⟨hl,h1.trans h2.symm,hv⟩

theorem addr_injective {q t u v x : Nat} (hv : v≤q) (hx : x≤q)
    (he : addr q t v=addr q u x) : t=u ∧ v=x := by
  unfold addr at he
  have h1 : (t*(q+1)+v)/(q+1)=t := by
    rw [Nat.mul_comm t, Nat.mul_add_div (by omega)]
    simp [Nat.div_eq_of_lt (by omega : v<q+1)]
  have h2 : (u*(q+1)+x)/(q+1)=u := by
    rw [Nat.mul_comm u, Nat.mul_add_div (by omega)]
    simp [Nat.div_eq_of_lt (by omega : x<q+1)]
  rw [he,h2] at h1
  subst u
  omega

noncomputable def fieldTable (q w o : Nat) (G : List Bool) : List Bool := by
  classical
  exact trim (List.ofFn fun j : Fin ((w+1)*(q+1)) =>
    if ∃ t≤w,j.val=addr q t (pval G o t) then true else false)

theorem fieldTable_length (q w o : Nat) (G : List Bool) :
    (fieldTable q w o G).length≤(w+1)*(q+1) := by
  unfold fieldTable
  exact (trim_length _).trans (le_of_eq List.length_ofFn)

theorem fieldTable_bit (q w o : Nat) (G : List Bool)
    (hl : o+w≤G.length) (hv : pval G o w≤q) (t x : Nat) (ht : t≤w) (hx : x≤q) :
    rawBit (addr q t x) (fieldTable q w o G) ↔ x=pval G o t := by
  classical
  have hb : addr q t x<(w+1)*(q+1) := by
    have he := Nat.mul_le_mul_right (q+1) ht
    unfold addr
    rw [Nat.succ_mul]
    omega
  unfold fieldTable
  rw [trim_bit]
  unfold rawBit
  rw [List.getElem?_ofFn]
  simp only [hb,dif_pos,Option.getD_some]
  simp
  constructor
  · rintro ⟨u,hu,he⟩
    have hp := (prefix_monotone G o w u hl hu).trans hv
    obtain ⟨rfl,he'⟩ := addr_injective hx hp he
    exact he'
  · intro he
    exact ⟨t,ht,by rw [he]⟩

theorem fieldTable_valid {q w o v : Nat} {G : List Bool}
    (hl : o+w≤G.length) (hv : pval G o w=v) (hq : v≤q) :
    FieldLocal q w o v G (fieldTable q w o G) := by
  have hb := hv ▸ hq
  have hp (t : Nat) (ht : t≤w) := (prefix_monotone G o w t hl ht).trans hb
  have hf (t x : Nat) (ht : t≤w) (hx : x≤q) := fieldTable_bit q w o G hl hb t x ht hx
  refine ⟨hl,hq,?_ ,?_ ,?_ ,?_⟩
  · exact (hf 0 0 (by omega) (by omega)).mpr (prefix_zero _ _).symm
  · exact (hf w v (Nat.le_refl _) hq).mpr hv.symm
  · intro t ht
    exact ⟨pval G o t,hp t ht,fun j hj=>hf t j ht hj⟩
  · intro t ht x hx y hy hx' hy'
    have h1 := (hf t x (by omega) hx).mp hx'
    have h2 := (hf (t+1) y (by omega) hy).mp hy'
    rw [h1,h2,prefix_step G o t (by omega)]

theorem fieldMatrix_exists_iff (q w o v : Nat) (G : List Bool) :
    (∃ C : List Bool,Canon C ∧ C.length≤(w+1)*(q+1) ∧
      Eval stdModel (numEnv q w o v) (strEnv G C) fieldMatrix) ↔
    o+w≤G.length ∧ value ((G.drop o).take w)=v ∧ v≤q := by
  constructor
  · rintro ⟨C,_,_,h⟩
    exact ((fieldMatrix_standard _ _ _ _ _ _).mp h).correct
  · rintro ⟨hl,hv,hq⟩
    exact ⟨fieldTable q w o G,trim_canon _,fieldTable_length _ _ _ _,
      (fieldMatrix_standard _ _ _ _ _ _).mpr (fieldTable_valid hl hv hq)⟩

#print axioms value_snoc
#print axioms prefix_zero
#print axioms prefix_step
#print axioms prefix_monotone
#print axioms fieldMatrix_standard
#print axioms FieldLocal.correct
#print axioms addr_injective
#print axioms fieldTable_length
#print axioms fieldTable_bit
#print axioms fieldTable_valid
#print axioms fieldMatrix_exists_iff
end ATG.GrammarField
