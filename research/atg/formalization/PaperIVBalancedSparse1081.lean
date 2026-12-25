import PaperIVBalancedIncidence1081
import PaperIVBalancedSparse1079
import PaperIVBalancedLiteral1080

/-! Exact old-language incidence semantics of the supplied marked dense
coefficient-slot input. This connects the finite C1080 sparsity proof to
the literal sparseInput formula; the formula does not merely assert a
promise by name. -/
namespace ATG.PaperIVBalanced1081
open PaperIVBalanced1079 PaperIVBalanced1078 PaperIVBalanced1077 PaperIVBalanced1080
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax

def OccM (M : Model) (r k i : M.Num) (I : M.Str) : Prop :=
  ∃ t,M.le t (ATGPaperIIIV0Arith.nv M 2) ∧ ∃ j,M.le j r ∧
    (M.bit (coeffM M r k t i j) I ∨ M.bit (coeffM M r k t j i) I)

def DistinctFour {α : Type*} (a b c d : α) : Prop :=
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

theorem rowWidth_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s rowWidth ↔
    ∀ k,M.le k (n 1)→ATGPaperIIIV0Arith.strict M k (n 1)→
      ∀ a,M.le a (n 0)→∀ b,M.le b (n 0)→∀ c,M.le c (n 0)→∀ d,M.le d (n 0)→
      DistinctFour a b c d→
      ¬(OccM M (n 0) k a (s 0) ∧ OccM M (n 0) k b (s 0) ∧
        OccM M (n 0) k c (s 0) ∧ OccM M (n 0) k d (s 0)) := by
  simp [rowWidth,DistinctFour,OccM,distinct4,neP,occursInRow,coefficient,coeffM,dim,
    all,existsN,free,bit,eq,le,lt,imp,PaperI.NativeFormula.not,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,add,mul,one,zero,succ,numeral,Eval,evalTerm,push,
    evalNatTerm_generic,ATGPaperIIIV0Arith.strict,ATGPaperIIIV0Arith.suc,ATGPaperIIIV0Arith.nv]

theorem coordinateDegree_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s coordinateDegree ↔
    ∀ i,M.le i (n 0)→∀ a,M.le a (n 1)→∀ b,M.le b (n 1)→∀ c,M.le c (n 1)→∀ d,M.le d (n 1)→
      ((ATGPaperIIIV0Arith.strict M a (n 1) ∧ ATGPaperIIIV0Arith.strict M b (n 1) ∧
        ATGPaperIIIV0Arith.strict M c (n 1) ∧ ATGPaperIIIV0Arith.strict M d (n 1)) ∧ DistinctFour a b c d)→
      ¬(OccM M (n 0) a i (s 0) ∧ OccM M (n 0) b i (s 0) ∧
        OccM M (n 0) c i (s 0) ∧ OccM M (n 0) d i (s 0)) := by
  simp [coordinateDegree,DistinctFour,OccM,distinct4,neP,occursInRow,coefficient,coeffM,dim,
    all,existsN,free,bit,eq,le,lt,imp,PaperI.NativeFormula.not,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,add,mul,one,zero,succ,numeral,Eval,evalTerm,push,
    evalNatTerm_generic,ATGPaperIIIV0Arith.strict,ATGPaperIIIV0Arith.suc,ATGPaperIIIV0Arith.nv]

theorem occurs_std {n m : Nat} (R : System (Fin (n+1)) m) (k : Fin m) (i : Fin (n+1)) :
    OccM listModel n k.val i.val (coefficientWord R) ↔ Appears R k i := by
  unfold OccM Appears
  change (∃ t : Nat,t≤2 ∧ ∃ j : Nat,j≤n ∧
    ((coefficientWord R).getD (((3*k.val+t)*(n+1)+i.val)*(n+1)+j) false=true ∨
    (coefficientWord R).getD (((3*k.val+t)*(n+1)+j)*(n+1)+i.val) false=true)) ↔ _
  rw [Nat.mul_comm 3 k.val]
  constructor
  · rintro ⟨t,ht,j,hj,h|h⟩
    · exact ⟨⟨t,by omega⟩,⟨j,by omega⟩,
        Or.inl ((coefficientWord_exact R k ⟨t,by omega⟩ i ⟨j,by omega⟩).mp h)⟩
    · exact ⟨⟨t,by omega⟩,⟨j,by omega⟩,
        Or.inr ((coefficientWord_exact R k ⟨t,by omega⟩ ⟨j,by omega⟩ i).mp h)⟩
  · rintro ⟨t,j,h|h⟩
    · exact ⟨t.val,by omega,j.val,by omega,Or.inl ((coefficientWord_exact R k t i j).mpr h)⟩
    · exact ⟨t.val,by omega,j.val,by omega,Or.inr ((coefficientWord_exact R k t j i).mpr h)⟩

def ThreeWidth {d m : Nat} (R : System (Fin d) m) : Prop :=
  ∀ k a b c d,DistinctFour a b c d→
    Appears R k a→Appears R k b→Appears R k c→Appears R k d→False

def ThreeDegree {d m : Nat} (R : System (Fin d) m) : Prop :=
  ∀ i a b c d,DistinctFour a b c d→
    Appears R a i→Appears R b i→Appears R c i→Appears R d i→False

theorem sparseInput_std {n m : Nat} (R : System (Fin (n+1)) m) (Z : List Bool)
    (hw : ThreeWidth R) (hd : ThreeDegree R) :
    Eval listModel (env n m) (strings (coefficientWord R) Z) sparseInput := by
  constructor
  · apply (rowWidth_semantics _ _ _).mpr
    intro k hk hks a ha b hb c hc d hD hdistinct hocc
    change Nat.le k m at hk
    change Nat.le k m ∧ k≠m at hks
    change Nat.le a n at ha
    change Nat.le b n at hb
    change Nat.le c n at hc
    change Nat.le d n at hD
    let K : Fin m := ⟨k,Nat.lt_of_le_of_ne hks.1 hks.2⟩
    let A : Fin (n+1) := ⟨a,Nat.lt_succ_of_le ha⟩
    let B : Fin (n+1) := ⟨b,Nat.lt_succ_of_le hb⟩
    let C : Fin (n+1) := ⟨c,Nat.lt_succ_of_le hc⟩
    let D : Fin (n+1) := ⟨d,Nat.lt_succ_of_le hD⟩
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩:=hdistinct
    exact hw K A B C D ⟨fun h=>hab (congrArg Fin.val h),fun h=>hac (congrArg Fin.val h),
      fun h=>had (congrArg Fin.val h),fun h=>hbc (congrArg Fin.val h),
      fun h=>hbd (congrArg Fin.val h),fun h=>hcd (congrArg Fin.val h)⟩
      ((occurs_std R K A).mp hocc.1) ((occurs_std R K B).mp hocc.2.1)
      ((occurs_std R K C).mp hocc.2.2.1) ((occurs_std R K D).mp hocc.2.2.2)
  · apply (coordinateDegree_semantics _ _ _).mpr
    intro i hi a ha b hb c hc d hD H hocc
    change Nat.le i n at hi
    change Nat.le a m at ha
    change Nat.le b m at hb
    change Nat.le c m at hc
    change Nat.le d m at hD
    obtain ⟨hstrict,hdistinct⟩:=H
    change (Nat.le a m ∧ a≠m) ∧ (Nat.le b m ∧ b≠m) ∧ (Nat.le c m ∧ c≠m) ∧ (Nat.le d m ∧ d≠m) at hstrict
    obtain ⟨hsa,hsb,hsc,hsd⟩:=hstrict
    let I : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
    let A : Fin m := ⟨a,Nat.lt_of_le_of_ne hsa.1 hsa.2⟩
    let B : Fin m := ⟨b,Nat.lt_of_le_of_ne hsb.1 hsb.2⟩
    let C : Fin m := ⟨c,Nat.lt_of_le_of_ne hsc.1 hsc.2⟩
    let D : Fin m := ⟨d,Nat.lt_of_le_of_ne hsd.1 hsd.2⟩
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩:=hdistinct
    exact hd I A B C D ⟨fun h=>hab (congrArg Fin.val h),fun h=>hac (congrArg Fin.val h),
      fun h=>had (congrArg Fin.val h),fun h=>hbc (congrArg Fin.val h),
      fun h=>hbd (congrArg Fin.val h),fun h=>hcd (congrArg Fin.val h)⟩
      ((occurs_std R A I).mp hocc.1) ((occurs_std R B I).mp hocc.2.1)
      ((occurs_std R C I).mp hocc.2.2.1) ((occurs_std R D I).mp hocc.2.2.2)

theorem packed_width {n m : Nat} (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3) :
    ThreeWidth (packedSystem R) := by
  intro k a b c d h ha hb hc hd
  exact packed_no_four_variables R hs k a b c d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha hb hc hd

theorem packed_degree {n m : Nat} (R : System (Fin n) m) (hs : ∀ r,(supportList R r).length≤3) :
    ThreeDegree (packedSystem R) := by
  intro i a b c d h ha hb hc hd
  exact packed_no_four_rows R hs i a b c d h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ha hb hc hd

end ATG.PaperIVBalanced1081
