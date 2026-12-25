import PaperIIINativeOnly

/-! A literal old-language normalized rank-one matrix/point lifting
theorem for variable dimensions, not just the prior MOD certificate.
The vector already contains chart coordinate 0; the first matrix row
is the same point. The only added cells are the actual outer-product
rectangle and one distinct final marker. -/
namespace ATG.PaperIVBalanced1079
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIINativeOnly

def dim (r : E) : E := succ r
def index (r i j : E) : E := add (mul i (dim r)) j
def indexM (M : Model) (r i j : M.Num) : M.Num := M.add (M.mul i (suc M r)) j

def vectorLayout : Formula :=
  let r := free 0
  (and (le (len 1) (succ (dim r))) (and (bit (dim r) 1) (bit zero 1))) 0

def matrixLayout : Formula :=
  let r := free 0
  let b := mul (dim r) (dim r)
  (and (le (len 1) (succ b)) (and (bit b 1)
    (and (bit zero 1)
      (all r fun i=>all r fun j=>
        iff (bit (index r i j) 1) (and (bit i 1) (bit j 1)))))) 0

def VLayout (M : Model) (r : M.Num) (Z : M.Str) : Prop :=
  M.le (M.length Z) (suc M (suc M r)) ∧ M.bit (suc M r) Z ∧ M.bit M.zero Z

def MLayout (M : Model) (r : M.Num) (W : M.Str) : Prop :=
  M.le (M.length W) (suc M (M.mul (suc M r) (suc M r))) ∧
  M.bit (M.mul (suc M r) (suc M r)) W ∧ M.bit M.zero W ∧
  ∀ i,M.le i r→∀ j,M.le j r→
    (M.bit (indexM M r i j) W ↔ M.bit i W ∧ M.bit j W)

def FirstRow (M : Model) (r : M.Num) (Z W : M.Str) : Prop :=
  ∀ i,M.le i r→(M.bit i Z ↔ M.bit i W)

theorem vectorLayout_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s vectorLayout ↔ VLayout M (n 0) (s 1) := by
  simp [vectorLayout,VLayout,dim,all,free,len,le,bit,PaperI.NativeFormula.and,
    add,one,zero,succ,Eval,evalTerm,push,evalNatTerm_generic,suc]

theorem matrixLayout_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s matrixLayout ↔ MLayout M (n 0) (s 1) := by
  simp only [matrixLayout,MLayout,dim,index,indexM,all,free,len,le,bit,imp,iff,
    PaperI.NativeFormula.and,add,mul,one,zero,succ,Eval,evalTerm,push,evalNatTerm_generic]
  constructor
  · rintro ⟨hl,hm,hz,h⟩
    exact ⟨hl,hm,hz,fun i hi j hj=>⟨(h i hi j hj).1,(h i hi j hj).2⟩⟩
  · rintro ⟨hl,hm,hz,h⟩
    exact ⟨hl,hm,hz,fun i hi j hj=>⟨(h i hi j hj).mp,(h i hi j hj).mpr⟩⟩

def projectBit (u r : E) : P :=
  or (eq u (dim r)) (and (le u r) (bit u 1))

theorem extractVector (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (hW : MLayout M (n 0) (s 1)) :
    ∃ Z,VLayout M (n 0) Z ∧ FirstRow M (n 0) Z (s 1) := by
  let F:=basic_facts M HV s
  let r:=n 0
  let b:=suc M (suc M r)
  obtain ⟨Z,hZ,he⟩ := comprehension_of_satisfies M HV ((projectBit (free 0) (free 1)) 0) n s b
  have he' (u : M.Num) (hu : strict M u b) :
      M.bit u Z ↔ u=suc M r ∨ M.le u r ∧ M.bit u (s 1) := by
    simpa only [projectBit,dim,free,eq,le,bit,PaperI.NativeFormula.and,
      PaperI.NativeFormula.or,add,one,succ,Eval,evalTerm,push,evalNatTerm_generic,suc,b,r,strict] using he u hu
  have hm : M.bit (suc M r) Z :=
    (he' _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have hFirst : FirstRow M r Z (s 1) := by
    intro i hi
    have hi' : strict M i (suc M r) := (F.B11 _ _).mp hi
    rw [he' _ (strict_le_trans F HV s _ _ _ hi' (le_suc F _ _ (le_refl F _)))]
    exact ⟨fun h=>(h.resolve_left hi'.2).2,fun h=>Or.inr ⟨hi,h⟩⟩
  exact ⟨Z,⟨hZ,hm,(hFirst M.zero (F.B9 _)).mpr hW.2.2.1⟩,hFirst⟩

def matrixBit (u r : E) : P :=
  or (eq u (mul (dim r) (dim r)))
    (existsN r fun i=>existsN r fun j=>
      and (eq u (index r i j)) (and (bit i 1) (bit j 1)))

theorem buildMatrix (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (hZ : VLayout M (n 0) (s 1)) :
    ∃ W,MLayout M (n 0) W ∧ FirstRow M (n 0) (s 1) W := by
  let F:=basic_facts M HV s
  let r:=n 0
  let D:=suc M r
  let b:=suc M (M.mul D D)
  obtain ⟨W,hW,h⟩ := comprehension_of_satisfies M HV ((matrixBit (free 0) (free 1)) 0) n s b
  have he (u : M.Num) (hu : strict M u b) :
      M.bit u W ↔ u=M.mul D D ∨ ∃ i,M.le i r ∧ ∃ j,M.le j r ∧
        u=indexM M r i j ∧ (M.bit i (s 1) ∧ M.bit j (s 1)) := by
    simpa only [matrixBit,index,indexM,dim,suc,strict,r,D,b,free,all,existsN,bit,eq,le,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,one,succ,numeral,zero,
      Eval,evalTerm,push,evalNatTerm_generic] using h u hu
  have hmark : M.bit (M.mul D D) W :=
    (he _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have hrow (i j : M.Num) (hi : M.le i r) (hj : M.le j r) :
      M.bit (indexM M r i j) W ↔ M.bit i (s 1) ∧ M.bit j (s 1) := by
    have hjD : strict M j D := (F.B11 j r).mp hj
    have hA : strict M (indexM M r i j) (M.mul D D) :=
      rect_inside_general F HV s i r j D hi hjD
    rw [he _ (strict_le_trans F HV s _ _ _ hA (le_suc F _ _ (le_refl F _)))]
    constructor
    · rintro (hbad|⟨i',hiA,j',hjA,hh,hv⟩)
      · exact False.elim (hA.2 hbad)
      · have hja : strict M j' D := (F.B11 j' r).mp hjA
        obtain ⟨hie,hje⟩ := rect_unique_general F HV s i i' j j' D hjD hja hh
        rwa [←hie,←hje] at hv
    · intro hv
      exact Or.inr ⟨i,hi,j,hj,rfl,hv⟩
  have hzero : M.le M.zero r := F.B9 _
  have hfirst (j : M.Num) (hj : M.le j r) :
      M.bit j W ↔ M.bit j (s 1) := by
    have hh := hrow M.zero j hzero hj
    change M.bit (M.add (M.mul M.zero D) j) W ↔ _ at hh
    rw [zero_mul F HV s,zero_add F HV s] at hh
    exact hh.trans ⟨fun h=>h.2,fun h=>⟨hZ.2.2,h⟩⟩
  refine ⟨W,⟨hW,hmark,(hfirst _ hzero).mpr hZ.2.2,?_⟩,?_⟩
  · intro i hi j hj
    rw [hrow _ _ hi hj,hfirst _ hi,hfirst _ hj]
  · intro i hi
    exact (hfirst i hi).symm

end ATG.PaperIVBalanced1079
