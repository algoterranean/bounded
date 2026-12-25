import PaperIVBalancedRect1081

/-! Actual old-language implicit rectangular row-copy compiler. The
expanded vector stores the chart and every row copy; equality path
coherence and literal source-row satisfaction in the copy positions
are checked by bounded formulas. The equivalence holds in every V0
model with no count, index-ranking or extra witness-closure premise. -/
namespace ATG.PaperIVBalanced1081
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIINativeOnly
open PaperIVBalanced1079

def rectLayoutFormula : Formula :=
  (and (le (len 1) (succ (rectArea (free 0) (free 1))))
      (and (bit (rectArea (free 0) (free 1)) 1) (bit zero 1))) 0

def rectLinks : Formula :=
  let r:=free 0
  let m:=free 1
  (all m fun k=>imp (lt k m) (all r fun j=>
    iff (bit (rectPos r k j) 1) (bit (rectPos r (succ k) j) 1))) 0

def rectSlot (r k t : E) : P :=
  existsN r fun i=>existsN r fun j=>
    and (bit (coefficient r k t i j) 0)
      (and (bit (rectPos r (succ k) i) 1) (bit (rectPos r (succ k) j) 1))

def rectRows : Formula :=
  let r:=free 0
  let m:=free 1
  (all m fun k=>imp (lt k m) (PaperI.NativeFormula.not
    (xorP (xorP (rectSlot r k zero) (rectSlot r k one)) (rectSlot r k (numeral 2))))) 0

def RectSlotTruth (M : Model) (r k t : M.Num) (I W : M.Str) : Prop :=
  ∃ i,M.le i r ∧ ∃ j,M.le j r ∧ M.bit (coeffM M r k t i j) I ∧
    (M.bit (rectPosM M r (suc M k) i) W ∧ M.bit (rectPosM M r (suc M k) j) W)

def RectRowTruth (M : Model) (r k : M.Num) (I W : M.Str) : Prop :=
  Xor (Xor (RectSlotTruth M r k M.zero I W) (RectSlotTruth M r k M.one I W))
    (RectSlotTruth M r k (nv M 2) I W)

theorem rectLinks_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s rectLinks ↔ RectCoherent M (n 0) (n 1) (s 1) := by
  simp only [rectLinks,RectCoherent,rectPos,rectPosM,all,free,bit,eq,lt,imp,iff,
    PaperI.NativeFormula.and,add,mul,one,succ,Eval,evalTerm,push,evalNatTerm_generic,strict,suc]
  constructor
  · intro h i hi j hj; exact ⟨(h i hi.1 hi j hj).1,(h i hi.1 hi j hj).2⟩
  · intro h i hi hi' j hj; exact ⟨(h i hi' j hj).mp,(h i hi' j hj).mpr⟩

theorem rectRows_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s rectRows ↔ ∀ k,M.le k (n 1)→strict M k (n 1)→
      ¬RectRowTruth M (n 0) k (s 0) (s 1) := by
  simp [rectRows,rectSlot,RectSlotTruth,RectRowTruth,coefficient,coeffM,rectPos,rectPosM,
    PaperIVBalanced1079.dim,Xor,xorP,all,existsN,free,bit,eq,le,lt,imp,PaperI.NativeFormula.not,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,one,zero,succ,numeral,
    Eval,evalTerm,push,evalNatTerm_generic,strict,suc,nv]

theorem rectSlot_iff (M : Model) (r m k t : M.Num) (I Z W : M.Str)
    (hk : M.le (suc M k) m) (h : RectRel M r m Z W) :
    RectSlotTruth M r k t I W ↔ SlotTruth M false r k t I Z := by
  constructor
  · rintro ⟨i,hi,j,hj,hc,h1,h2⟩
    exact ⟨i,hi,j,hj,hc,(h _ hk i hi).mp h1,(h _ hk j hj).mp h2⟩
  · rintro ⟨i,hi,j,hj,hc,h1,h2⟩
    exact ⟨i,hi,j,hj,hc,(h _ hk i hi).mpr h1,(h _ hk j hj).mpr h2⟩

theorem rectRows_iff (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M) (I Z W : M.Str)
    (h : RectRel M (n 0) (n 1) Z W) :
    Eval M n (fun i=>if i=0 then I else W) rectRows ↔
      Eval M n (fun i=>if i=0 then I else Z) (rowChecks false) := by
  rw [rectRows_semantics,rowChecks_semantics]
  simp only [if_true,if_false,Nat.one_ne_zero,RectRowTruth,RowTruth,Xor]
  let F:=basic_facts M HV (fun _=>W)
  have same (k : M.Num) (hk : strict M k (n 1)) (t : M.Num) :
      RectSlotTruth M (n 0) k t I W ↔ SlotTruth M false (n 0) k t I Z :=
    rectSlot_iff M (n 0) (n 1) k t I Z W (suc_le_of_strict F _ _ hk) h
  constructor
  · intro h k hk hs
    simpa only [same k hs] using h k hk hs
  · intro h k hk hs
    simpa only [same k hs] using h k hk hs

def rectSpec : Formula := .and inputWellFormed (.and rectLayoutFormula (.and rectLinks rectRows))

def rectOnly : FullFormula :=
  .someS (.bounded (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rectSpec))

theorem rectOnly_iff_vectorOnly (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : Holds M n s rectOnly ↔ Holds M n s vectorOnly := by
  have hs (W : M.Str) : subSEnv M (push W s) (fun i=>if i=0 then 1 else 0)=
      (fun i=>if i=0 then s 0 else W) := by
    funext i; by_cases he : i=0 <;> simp [subSEnv,push,he]
  constructor
  · rintro ⟨W,hW⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rectSpec) at hW
    rw [eval_subBound,hs W] at hW
    have hw:RectLayout M (n 0) (n 1) W := (rect_layout_sem _ _ _).mp hW.2.1
    have hc:RectCoherent M (n 0) (n 1) W := (rectLinks_semantics _ _ _).mp hW.2.2.1
    obtain ⟨Z,hZ,h⟩:=extractRoot M HV n (fun i=>if i=0 then s 0 else W) hw hc
    change RectRel M (n 0) (n 1) Z W at h
    refine ⟨Z,?_⟩
    change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec)
    rw [eval_subBound,hs Z]
    exact ⟨(input_independent M n (s 0) Z W).mpr hW.1,
      (vectorLayout_semantics _ _ _).mpr hZ,(rectRows_iff M HV n (s 0) Z W h).mp hW.2.2.2⟩
  · rintro ⟨Z,hZ⟩
    change Eval M n (push Z s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hZ
    rw [eval_subBound,hs Z] at hZ
    have hz:VLayout M (n 0) Z:=(vectorLayout_semantics _ _ _).mp hZ.2.1
    obtain ⟨W,hW,h⟩:=buildRect M HV n (fun i=>if i=0 then s 0 else Z) hz
    change RectRel M (n 0) (n 1) Z W at h
    refine ⟨W,?_⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) rectSpec)
    rw [eval_subBound,hs W]
    exact ⟨(input_independent M n (s 0) Z W).mp hZ.1,
      (rect_layout_sem _ _ _).mpr hW,
      (rectLinks_semantics _ _ _).mpr (rectRel_coherent M HV _ _ _ _ h),
      (rectRows_iff M HV n (s 0) Z W h).mpr hZ.2.2⟩

end ATG.PaperIVBalanced1081
