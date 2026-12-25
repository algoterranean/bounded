import PaperIVBalanced1079

/-! Same literal finite list of three-slot homogeneous quadratic rows
on both sides; normalized rank-one witnesses are encoded by a single
dense marked matrix. Coefficient data is an actual finite dense slot
array in string 0. Each slot has zero or one pair; no hidden arbitrary
function, no arithmetic addition of unbounded bits is needed. -/
namespace ATG.PaperIVBalanced1079
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIINativeOnly

def coefficient (r k slot i j : E) : E :=
  add (mul (add (mul (add (mul (numeral 3) k) slot) (dim r)) i) (dim r)) j

def coeffM (M : Model) (r k slot i j : M.Num) : M.Num :=
  M.add (M.mul (M.add (M.mul (M.add (M.mul (nv M 3) k) slot) (suc M r)) i) (suc M r)) j

def slotValue (matrix : Bool) (r k slot : E) : P :=
  existsN r fun i=>existsN r fun j=>
    and (bit (coefficient r k slot i j) 0)
      (if matrix then bit (index r i j) 1 else and (bit i 1) (bit j 1))

def xorP (a b : P) : P := or (and a (not b)) (and (not a) b)

def rowValue (matrix : Bool) (r k : E) : P :=
  xorP (xorP (slotValue matrix r k zero) (slotValue matrix r k one))
    (slotValue matrix r k (numeral 2))

def rowChecks (matrix : Bool) : Formula :=
  let r:=free 0
  let m:=free 1
  (all m fun k=>imp (lt k m) (not (rowValue matrix r k))) 0

/-- A row slot contains at most one literal monomial (or is empty). -/
def slotWellFormed (r k slot : E) : P :=
  all r fun i=>all r fun j=>all r fun i' =>all r fun j' =>
    imp (and (bit (coefficient r k slot i j) 0)
      (bit (coefficient r k slot i' j') 0)) (and (eq i i') (eq j j'))

def inputWellFormed : Formula :=
  let r:=free 0
  let m:=free 1
  (all m fun k=>imp (lt k m)
      (all (numeral 2) fun slot=>slotWellFormed r k slot)) 0

def SlotTruth (M : Model) (matrix : Bool) (r k slot : M.Num) (I Z : M.Str) : Prop :=
  ∃ i,M.le i r ∧ ∃ j,M.le j r ∧ M.bit (coeffM M r k slot i j) I ∧
    (if matrix then M.bit (indexM M r i j) Z else M.bit i Z ∧ M.bit j Z)

def Xor (p q : Prop) : Prop := (p ∧ ¬q) ∨ (¬p ∧ q)

def RowTruth (M : Model) (matrix : Bool) (r k : M.Num) (I Z : M.Str) : Prop :=
  Xor (Xor (SlotTruth M matrix r k M.zero I Z) (SlotTruth M matrix r k M.one I Z))
    (SlotTruth M matrix r k (nv M 2) I Z)

theorem rowChecks_semantics (M : Model) (matrix : Bool) (n : NEnv M) (s : SEnv M) :
    Eval M n s (rowChecks matrix) ↔
      ∀ k,M.le k (n 1)→strict M k (n 1)→¬RowTruth M matrix (n 0) k (s 0) (s 1) := by
  cases matrix <;>
    simp [rowChecks,rowValue,slotValue,coefficient,coeffM,index,indexM,dim,Xor,RowTruth,SlotTruth,
      xorP,all,existsN,free,bit,eq,le,lt,imp,PaperI.NativeFormula.not,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      add,mul,one,zero,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic,strict,suc,nv]

theorem slots_same (M : Model) (r k slot : M.Num) (I Z W : M.Str)
    (hW : MLayout M r W) (h : FirstRow M r Z W) :
    SlotTruth M false r k slot I Z ↔ SlotTruth M true r k slot I W := by
  constructor
  · rintro ⟨i,hi,j,hj,hc,hz⟩
    exact ⟨i,hi,j,hj,hc,(hW.2.2.2 i hi j hj).mpr ⟨(h i hi).mp hz.1,(h j hj).mp hz.2⟩⟩
  · rintro ⟨i,hi,j,hj,hc,hw⟩
    have hz:=(hW.2.2.2 i hi j hj).mp hw
    exact ⟨i,hi,j,hj,hc,⟨(h i hi).mpr hz.1,(h j hj).mpr hz.2⟩⟩

theorem rows_same (M : Model) (n : NEnv M) (I Z W : M.Str)
    (hW : MLayout M (n 0) W) (h : FirstRow M (n 0) Z W) :
    Eval M n (fun i=>if i=0 then I else Z) (rowChecks false) ↔
      Eval M n (fun i=>if i=0 then I else W) (rowChecks true) := by
  rw [rowChecks_semantics,rowChecks_semantics]
  simp only [if_true,if_false,Nat.one_ne_zero,RowTruth,Xor]
  simp only [slots_same M (n 0) _ _ I Z W hW h]

def vectorSpec : Formula := .and inputWellFormed (.and vectorLayout (rowChecks false))
def rankSpec : Formula := .and inputWellFormed (.and matrixLayout (rowChecks true))

def vectorOnly : FullFormula :=
  .someS (.bounded (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec))

def rankOnly : FullFormula :=
  .someS (.bounded (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rankSpec))

theorem input_independent (M : Model) (n : NEnv M) (I Z W : M.Str) :
    Eval M n (fun i=>if i=0 then I else Z) inputWellFormed ↔
      Eval M n (fun i=>if i=0 then I else W) inputWellFormed := by
  simp [inputWellFormed,slotWellFormed,coefficient,dim,all,free,bit,eq,le,lt,imp,
    PaperI.NativeFormula.and,add,mul,one,zero,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic]

/-- Literal variable-dimension equivalence in EVERY bare V0 model.
No rank factor, function graph, external witness oracle, or closure
stronger than old bounded comprehension appears in the rank sentence. -/
theorem rankOnly_iff_vectorOnly (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : Holds M n s rankOnly ↔ Holds M n s vectorOnly := by
  have hs (W : M.Str) : subSEnv M (push W s) (fun i=>if i=0 then 1 else 0)=
      (fun i=>if i=0 then s 0 else W) := by
    funext i; by_cases he : i=0 <;> simp [subSEnv,push,he]
  constructor
  · rintro ⟨W,hW⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rankSpec) at hW
    rw [eval_subBound,hs W] at hW
    have hw : MLayout M (n 0) W := (matrixLayout_semantics _ _ _).mp hW.2.1
    obtain ⟨Z,hZ,h⟩ := extractVector M HV n (fun i=>if i=0 then s 0 else W) hw
    change VLayout M (n 0) Z at hZ
    change FirstRow M (n 0) Z W at h
    refine ⟨Z,?_⟩
    change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec)
    rw [eval_subBound,hs Z]
    exact ⟨(input_independent M n (s 0) Z W).mpr hW.1,
      (vectorLayout_semantics _ _ _).mpr hZ,(rows_same M n (s 0) Z W hw h).mpr hW.2.2⟩
  · rintro ⟨Z,hZ⟩
    change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hZ
    rw [eval_subBound,hs Z] at hZ
    have hz : VLayout M (n 0) Z := (vectorLayout_semantics _ _ _).mp hZ.2.1
    obtain ⟨W,hW,h⟩ := buildMatrix M HV n (fun i=>if i=0 then s 0 else Z) hz
    change FirstRow M (n 0) Z W at h
    refine ⟨W,?_⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rankSpec)
    rw [eval_subBound,hs W]
    exact ⟨(input_independent M n (s 0) Z W).mp hZ.1,
      (matrixLayout_semantics _ _ _).mpr hW,(rows_same M n (s 0) Z W hW h).mp hZ.2.2⟩
end ATG.PaperIVBalanced1079
