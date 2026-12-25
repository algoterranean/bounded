import PaperIVBalancedCompare1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted PaperI.NativeFormula
open PaperIVBalanced1078 PaperIVBalanced1080
set_option maxHeartbeats 2000000

/-- A direct finite bit-prefix value, little-endian with zero-default. -/
def prefixVal (A : List Bool) : Nat→Nat
  | 0=>0
  | n+1=>prefixVal A n+2^n*bitValue (A.getD n false)

theorem prefixVal_bound (A : List Bool) (n : Nat) : prefixVal A n<2^n := by
  induction n with
  | zero=>simp [prefixVal]
  | succ n ih=>
    rw [prefixVal,pow_succ]
    cases A.getD n false <;> simp [bitValue] <;> omega

theorem unsignedValue_append (A B : List Bool) :
    unsignedValue (A++B)=unsignedValue A+2^A.length*unsignedValue B := by
  induction A with
  | nil=>simp [unsignedValue]
  | cons a as ih=>
    rw [List.cons_append,unsignedValue,unsignedValue,ih,List.length_cons,pow_succ]
    rw [Nat.mul_add]
    ac_rfl

theorem prefixVal_take (A : List Bool) (n : Nat) (h:n≤A.length) :
    prefixVal A n=unsignedValue (A.take n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have hn:n<A.length:=by omega
    rw [prefixVal,ih (by omega),List.take_succ_eq_append_getElem hn,unsignedValue_append,
      List.length_take,Nat.min_eq_left (by omega),List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn,
      Option.getD_some]
    simp [unsignedValue]

def LexList (A B : List Bool) (w : Nat) : Prop :=
  ∃ j<w,A.getD j false=false ∧ B.getD j false=true ∧
    ∀ k<w,j<k→A.getD k false=B.getD k false

theorem lexical_list_step (A B : List Bool) (i : Nat) :
    LexList A B (i+1)↔
      (A.getD i false=B.getD i false ∧ LexList A B i)∨
      (A.getD i false=false ∧ B.getD i false=true) := by
  constructor
  · rintro ⟨j,hj,ha,hb,hEq⟩
    by_cases he:j=i
    · subst j;exact Or.inr ⟨ha,hb⟩
    · refine Or.inl ⟨hEq i (by omega) (by omega),j,by omega,ha,hb,?_⟩
      intro k hk hjk
      exact hEq k (by omega) hjk
  · rintro (⟨he,j,hj,ha,hb,hEq⟩|⟨ha,hb⟩)
    · refine ⟨j,by omega,ha,hb,?_⟩
      intro k hk hjk
      by_cases he':k=i
      · subst k;exact he
      · exact hEq k (by omega) hjk
    · exact ⟨i,by omega,ha,hb,fun k hk hi=>False.elim (by omega)⟩

theorem lexical_list_exact (A B : List Bool) (w : Nat) :
    LexList A B w ↔ prefixVal A w<prefixVal B w := by
  induction w with
  | zero=>simp [LexList,prefixVal]
  | succ w ih=>
    rw [lexical_list_step,ih,prefixVal,prefixVal]
    have ha:=prefixVal_bound A w
    have hb:=prefixVal_bound B w
    cases A.getD w false <;> cases B.getD w false <;> simp [bitValue] <;> omega

theorem lexical_list_unsigned (A B : List Bool) (w : Nat) (ha:A.length=w) (hb:B.length=w) :
    LexList A B w ↔ unsignedValue A<unsignedValue B := by
  rw [lexical_list_exact,prefixVal_take _ _ (by omega),prefixVal_take _ _ (by omega),
    List.take_of_length_le (by omega),List.take_of_length_le (by omega)]

theorem bool_eq_of_iff (a b : Bool) : (a=true↔b=true)↔a=b := by cases a <;> cases b <;> simp

theorem lexical_model_list_exact (A B : List Bool) (w : Nat) :
    LexLess listModel A B w↔LexList A B w := by
  unfold LexLess LexList ATGPaperIIIV0Arith.strict
  simp [listModel,Bool.not_eq_true,←iff_iff_implies_and_implies,bool_eq_of_iff]
  constructor
  · rintro ⟨j,⟨hj,hn⟩,ha,hb,hEq⟩
    exact ⟨j,by omega,ha,hb,fun k hk hjk=>hEq k (by omega) (by omega) (by omega) (by omega)⟩
  · rintro ⟨j,hj,ha,hb,hEq⟩
    exact ⟨j,⟨by omega,by omega⟩,ha,hb,fun k hk hkn hjk hjkn=>hEq k (by omega) (by omega)⟩

/-- Standard finite cost decoding: rejection of candidate<current under
the actual old-language lexical predicate is exactly the original LOC
local-optimum assertion, not a replacement definition. -/
theorem loc_lexical_optimal {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) :
    ¬LexLess listModel (L.cost (L.next s)) (L.cost s) w ↔ L.optimal s := by
  rw [lexical_model_list_exact,lexical_list_unsigned _ _ _ (by simp [LOC.cost]) (by simp [LOC.cost])]
  exact Nat.not_lt

theorem loc_mux_no_improvement {n k l w : Nat} (L : LOC n k l w) (s : Fin n→Bool) :
    normalizedWord s (L.next s) (L.cost s) (L.cost (L.next s))=s ↔
      ¬LexLess listModel (L.cost (L.next s)) (L.cost s) w := by
  rw [loc_lexical_optimal]
  exact normalizedWord_fixed_iff L.next L.cost w (fun z=>by simp [LOC.cost]) s

end ATG.PaperIVBalanced1085
