import PaperIIINativeRawWidth

namespace ATGPaperIIINativeIteration
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativePlan
open ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllEdge ATGPaperIIINativeAllDNF ATGPaperIIINativeWidth ATGPaperIIINativeRawWidth
open ATG.GuardedResourcePrograms hiding pairM
set_option linter.unusedSimpArgs false

def nativeInitTruth (M : Model) (q n T x : M.Num) : Prop :=
  x=M.zero ∨ x=inCol M q M.zero ∨ x=headCol M q n T M.zero M.zero ∨
    x=headCol M q n T M.one M.zero ∨ x=outLenCol M q n T M.zero

/-- Genuine initial physical one-hot fields, blank work cells and empty
    output: all remaining physical bits are false. -/
def nativeInit : Formula :=
  let u:=free 0
  let q:=free 3
  let n:=free 4
  let T:=free 5
  let B:=free 6
  (existsN B fun x=>existsN one fun p=>
    and (eq u (pairE x p)) (iff (eq p zero)
      (or (eq x zero)
        (or (eq x (add (add q (numeral 2)) zero))
          (or (eq x (hCol q n T zero zero))
            (or (eq x (hCol q n T one zero))
              (eq x (add (cOut q n T) zero)))))) )) 0

theorem nativeInit_sem (M : Model) (n : NEnv M) (s : SEnv M) (u : M.Num) :
    Eval M (push u n) s nativeInit ↔ ∃ x,M.le x (n 5) ∧ ∃ p,M.le p M.one ∧
      u=literalKey M x p ∧ (p=M.zero ↔ nativeInitTruth M (n 2) (n 3) (n 4) x) := by
  simp only [nativeInit,existsN,PaperI.NativeFormula.and,PaperI.NativeFormula.or,iff,imp,eq,
    zero,one,succ,add,mul,numeral,free,Eval,evalTerm,push,pairE,pairT_model,evalNatTerm_generic,
    hCol,cHead,cCell,cOut,nativeInitTruth,inCol,headCol,headBaseM,outLenCol,outBaseM,cellBaseM,suc,literalKey]
  simp only [iff_iff_implies_and_implies]
  exact ⟨id,id⟩

def nativeEnv {M : Model} (q n T : M.Num) : NEnv M :=
  fun j=>if j=0 then fullWidth M (rawWidth M q n T) else if j=1 then T
    else if j=2 then q else if j=3 then n else if j=4 then T else rawWidth M q n T

/-- An actual MCVP history for all native field gates. Initial rails are
    correct, and any chronological row with the physical shape and dual
    rails yields the exact next-plan DNF field semantics without additional
    unspecified width bounds. The still-open global invariant must show
    these row hypotheses hold at every time before physical reconstruction. -/
theorem TV0_native_conditional_rows (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n T : M.Num) (s : SEnv M) :
    let q:=nv M C.q
    let B:=rawWidth M q n T
    let g:=fullWidth M B
    ∃ W : M.Str,
      (∀ x,M.le x B→∀ p,M.le p M.one→
        (RowBit M W M.zero (literalKey M x p) ↔ (p=M.zero ↔ nativeInitTruth M q n T x))) ∧
      ∀ z,M.le z T→∀ y,M.le y B→∀ p,M.le p M.one→
        ∀ Old : M.Num→Prop,LocalShape M q n T z Old→
        (∀ x p,M.le p M.one→(RowBit M W z (literalKey M x p) ↔ (Old x ↔ p=M.zero)))→
        ∃ S P,Selected M q n T z (s 0) Old S ∧ PlanFor M C n S P ∧
          (RowBit M W (suc M z) (literalKey M y p) ↔
            ∃ extra,FieldPlan M q n T y p extra S P ∧ ExtraTruth M g extra (RowBit M W z)) := by
  let BF:=basic_facts M HV s
  let q:=nv M C.q
  let B:=rawWidth M q n T
  let g:=fullWidth M B
  let ns:=nativeEnv q n T
  have h3 : M.le (nv M 3) B := sumM_bound BF HV s _ _ (by simp [rawBounds])
  have hOne : M.le M.one B := by
    rw [← nv_one BF HV s]; exact le_trans BF HV s _ _ _ (nv_le BF 1 3 (by decide)) h3
  obtain ⟨W,hI,hD⟩ := actual_DNF_iteration M HV hTV nativeSelectorAnd (nativeAllOr C) nativeInit ns s
  refine ⟨W,?_,?_⟩
  · intro x hx p hp
    have hRail := rail_width BF HV s B x p hx (le_trans BF HV s _ _ _ hp hOne)
    rw [hI _ hRail,nativeInit_sem]
    constructor
    · rintro ⟨x',hx',p',hp',heq,h⟩
      obtain ⟨e1,e2⟩ := pairM_injective BF HV s _ _ _ _ heq
      subst x' p'; exact h
    · intro h
      exact ⟨x,hx,p,hp,rfl,h⟩
  · intro z hz y hy p hp' Old hShape hRails
    have hPair := rail_width BF HV s B y p hy (le_trans BF HV s _ _ _ hp' hOne)
    obtain ⟨S,P,hS,hP,H⟩ := native_all_bit_DNF M HV C E0 hp ns s z y p rfl
      (le_trans BF HV s _ _ _ hy (raw_width BF HV s B)) hp' Old (RowBit M W z) hShape hRails
      (full_native_width BF HV s q n T z y p (s 0) C hy hp')
    refine ⟨S,P,hS,hP,?_⟩
    exact (hD z hz _ hPair).trans H

end ATGPaperIIINativeIteration
#print axioms ATGPaperIIINativeIteration.nativeInit_sem
#print axioms ATGPaperIIINativeIteration.TV0_native_conditional_rows
