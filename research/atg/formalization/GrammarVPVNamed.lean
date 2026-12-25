import GrammarVPVSorted

/-! Exact sorted realization of all four named predicate/FP symbols in
the manuscript N_term. Actual standard and retained grammar models. -/
namespace ATG.GrammarVPVNamed
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.GrammarNamedModel ATG.GrammarNamedSentence ATG.GrammarVPVSorted
open ATG.GrammarCut ATG.PowerGrammarHorizon ATG.GrammarRecords ATG.GrammarCYKAlgorithm ATG.GrammarBundleCut
open Filter
noncomputable section

abbrev Str := Car Ty.str
abbrev Num := Car Ty.num
abbrev CStr := CutCar Ty.str
abbrev CNum := CutCar Ty.num

def bnum (b : Bool) : Nat := if b then 1 else 0
theorem bnum_le (b : Bool) : bnum b≤1 := by cases b <;> decide
theorem bnum_eq (a b : Bool) : bnum a=bnum b ↔ a=b := by
  cases a <;> cases b <;> decide

def unary (f : Str→Bool) : Op 1 (fun _=>Ty.str) Ty.num where
  run v := bnum (f (v 0))
  exponent := 1
  bound v := by
    have h:=bnum_le (f (v 0))
    change bnum _ ≤ (2+∑ j,size Ty.str (v j))^1
    simp only [Nat.pow_one]
    omega

def binary (f : Str→Str→Bool) : Op 2 (fun _=>Ty.str) Ty.num where
  run v := bnum (f (v 0) (v 1))
  exponent := 1
  bound v := by
    have h:=bnum_le (f (v 0) (v 1))
    change bnum _ ≤ (2+∑ j,size Ty.str (v j))^1
    simp only [Nat.pow_one]
    omega

def valid : Op 1 (fun _=>Ty.str) Ty.num := unary fun G=>(decodeGrammar G.val).isSome
def marked : Op 1 (fun _=>Ty.str) Ty.num := unary fun F=>decide (0<F.val.length)
def cyk : Op 2 (fun _=>Ty.str) Ty.num := binary fun G F=>cykMember G.val F.val (F.val.length-1)
def p2 : Op 1 (fun _=>Ty.str) Ty.num := unary fun F=>power2Raw F.val (F.val.length-1)

def one : Op 0 (fun _=>Ty.num) Ty.num where
  run _ := (1 : Nat)
  exponent := 1
  bound _ := by simp [size]

def oneC : CNum := capply one Fin.elim0

theorem oneC_seq : oneC.val=GrammarVPVSorted.seq Ty.num (fun _=>(1 : Nat)) := by
  unfold oneC capply
  apply Quotient.sound
  exact Filter.Eventually.of_forall fun _=>rfl

theorem unary_seq (f : Op 1 (fun _=>Ty.str) Ty.num) (x : CStr)
    (r : Nat→Str) (h : GrammarVPVSorted.seq Ty.str r=x.val) :
    (capply f ![x]).val=GrammarVPVSorted.seq Ty.num (fun i=> f.run ![r i]) := by
  change qapply f (fun j=>(![x] j).val)=_
  have he : (fun j=>(![x] j).val)=(fun j=>GrammarVPVSorted.seq Ty.str (![r] j)) := by
    funext j
    have hj : j=0 := by omega
    subst j; exact h.symm
  rw [he,qapply_seq]
  congr 1
  funext i
  apply congrArg f.run
  funext j
  have hj : j=0 := by omega
  subst j; rfl

theorem binary_seq (f : Op 2 (fun _=>Ty.str) Ty.num) (x y : CStr)
    (r s : Nat→Str) (hr : GrammarVPVSorted.seq Ty.str r=x.val) (hs : GrammarVPVSorted.seq Ty.str s=y.val) :
    (capply f ![x,y]).val=GrammarVPVSorted.seq Ty.num (fun i=> f.run ![r i,s i]) := by
  change qapply f (fun j=>(![x,y] j).val)=_
  have he : (fun j=>(![x,y] j).val)=(fun j=>GrammarVPVSorted.seq Ty.str (![r,s] j)) := by
    funext j
    have hj : j=0 ∨ j=1 := by
      have h : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
      exact h.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
    rcases hj with rfl|rfl
    · exact hr.symm
    · exact hs.symm
  rw [he,qapply_seq]
  congr 1
  funext i
  apply congrArg f.run
  funext j
  have hj : j=0 ∨ j=1 := by
    have h : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
    exact h.imp (fun h=>Fin.ext h) (fun h=>Fin.ext h)
  rcases hj with rfl|rfl <;> rfl

/-- Closed sorted N_term quantifier semantics; input variables G,F
have the string sort, and decisions return number bits. -/
def TotalStd : Prop := ∃ G : Str, valid.run ![G]=(1 : Nat) ∧
  ∀ F : Str,marked.run ![F]=(1 : Nat)→cyk.run ![G,F]=p2.run ![F]
def TotalCut : Prop := ∃ G : CStr,capply valid ![G]=oneC ∧
  ∀ F : CStr,capply marked ![F]=oneC→capply cyk ![G,F]=capply p2 ![F]

theorem std_false : ¬TotalStd := by
  rintro ⟨G,hG,h⟩
  apply standard_named_false
  refine ⟨Sum.inr G,?_,?_⟩
  · change Sum.inl (bnum ((decodeGrammar G.val).isSome))=Sum.inl 1
    exact congrArg Sum.inl hG
  · intro F hm
    cases F with
    | inl n => change (Sum.inl 0 : Val)=Sum.inl 1 at hm; exact (by cases hm)
    | inr F =>
      change Sum.inl (bnum (decide (0<F.val.length)))=Sum.inl 1 at hm
      have he : marked.run ![F]=(1 : Nat) := Sum.inl.inj hm
      have hr := h F he
      change Sum.inl (bnum (cykMember G.val F.val (F.val.length-1)))=
        Sum.inl (bnum (power2Raw F.val (F.val.length-1)))
      exact congrArg Sum.inl hr

def gseq (i : Nat) : Str := ⟨code (depth i),code_canon _⟩
def gcut : CStr := ⟨GrammarVPVSorted.seq Ty.str gseq,literal_grammar_retained⟩

theorem cut_true : TotalCut := by
  refine ⟨gcut,?_,?_⟩
  · apply Subtype.ext
    rw [unary_seq valid gcut gseq rfl,oneC_seq]
    apply Quotient.sound
    apply Filter.Eventually.of_forall
    intro i
    change bnum ((decodeGrammar (code (depth i))).isSome)=1
    simp [bnum,code_decodes _ (depth_pos i)]
  · intro F hm
    let r := rep F.val
    have hr : GrammarVPVSorted.seq Ty.str r=F.val := rep_eq _
    have hp : Poly (ofSeq fun i=>(r i).val.length) := by
      change Poly (qsize Ty.str (GrammarVPVSorted.seq Ty.str r))
      rw [hr]
      exact F.property
    have hm' := congrArg Subtype.val hm
    rw [unary_seq marked F r hr,oneC_seq] at hm'
    have hb : ∀ᶠ i in (U : Filter Nat),0<(r i).val.length := by
      have he : ∀ᶠ i in (U : Filter Nat), marked.run ![r i]=(1 : Nat) := Quotient.exact hm'
      exact he.mono fun i hi=>by
        change bnum (decide (0<(r i).val.length))=1 at hi
        by_contra hh
        simp [bnum,hh] at hi
    obtain ⟨k,hk⟩ := hp
    have hh := ((leM_seq _ _).mp hk).and (polynomial_below_grammar_horizon k)
    apply Subtype.ext
    rw [binary_seq cyk gcut F gseq r rfl hr,unary_seq p2 F r hr]
    apply Quotient.sound
    exact (hb.and hh).mono fun i h=>by
      let s := r i
      let n := s.val.length-1
      have hn : s.val.length=n+1 := by dsimp [n,s]; omega
      have horizon : n<2^(depth i+1) := by dsimp [n,s]; omega
      have hRec : recognizes (code (depth i)) s.val n ↔
          ATG.TwoSorted.Eval stdModel (fun _=>n) (fun _=>s.val) P2Raw := by
        rw [grammar_recognition _ _ _ (depth_pos i),P2Raw_standard]
        constructor
        · rintro ⟨h1,h2,⟨j,hj,hj'⟩,h3⟩
          exact ⟨h1,h2,⟨j,hj'⟩,h3⟩
        · rintro ⟨h1,h2,⟨j,hj⟩,h3⟩
          refine ⟨h1,h2,⟨j,?_,hj⟩,h3⟩
          by_contra h'
          have hp := Nat.pow_le_pow_right (by decide : 0<2) (show depth i+1≤j by omega)
          omega
      exact congrArg bnum ((decisions_agree (code (depth i)) s.val n).mpr hRec)

#print axioms bnum_le
#print axioms bnum_eq
#print axioms oneC_seq
#print axioms unary_seq
#print axioms binary_seq
#print axioms std_false
#print axioms cut_true
end
end ATG.GrammarVPVNamed
