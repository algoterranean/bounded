import PaperIIINativeWidth

namespace ATGPaperIIINativeRawWidth
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIINativeSelectorEdge ATGPaperIIINativePlan ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllEdge
open ATGPaperIIINativeWidth ATG.GuardedResourcePrograms

def sumM (M : Model) : List M.Num→M.Num
  | []=>M.zero
  | x::xs=>M.add x (sumM M xs)

def rawBounds (M : Model) (q n T : M.Num) : List M.Num :=
  [suc M q,suc M n,T,nv M 3,inCol M q (suc M n),headCol M q n T M.one T,
    suc M (cellCol M q n T M.one T),outLenCol M q n T T,outBitCol M q n T T]

def rawWidth (M : Model) (q n T : M.Num) : M.Num := sumM M (rawBounds M q n T)

variable {M : Model} (BF : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include BF HV s

theorem sumM_bound (x : M.Num) (L : List M.Num) (h : x∈L) : M.le x (sumM M L) := by
  induction L with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact BF.B8 _ _
    · exact le_trans BF HV s _ _ _ (ih h) (by rw [sumM,add_comm BF HV s]; exact BF.B8 _ _)

theorem head_col_mono (q n T t x : M.Num) (ht : M.le t M.one) (hx : M.le x T) :
    M.le (headCol M q n T t x) (headCol M q n T M.one T) :=
  add_le_add_left BF HV s _ _ _
    (add_mono2 BF HV s _ _ _ _ (mul_mono BF HV s _ _ _ ht) hx)

theorem cell_col_mono (q n T t x : M.Num) (ht : M.le t M.one) (hx : M.le x T) :
    M.le (cellCol M q n T t x) (cellCol M q n T M.one T) :=
  add_le_add_left BF HV s _ _ _ (mul_mono_left BF HV s _ _ _
    (add_mono2 BF HV s _ _ _ _ (mul_mono BF HV s _ _ _ ht) hx))

theorem req_raw_bound (q n T z : M.Num) (F : M.Str) (S : Selector M)
    (hs : StaticSelected M q n T z F S) (x : M.Num) (b : Prop)
    (hr : Req M q n T S x b) : M.le x (rawWidth M q n T) := by
  obtain ⟨hc,hh,_,h0T,_,h1T,_,hlT,_,_,_,_⟩ := hs
  have hSum (v : M.Num) (hv : v∈rawBounds M q n T) : M.le v (rawWidth M q n T) := sumM_bound BF HV s v _ hv
  have hC0 := cell_col_mono BF HV s q n T M.zero S.h0 (BF.B9 _) h0T
  have hC1 := cell_col_mono BF HV s q n T M.one S.h1 (le_refl BF _) h1T
  have hCb := hSum (suc M (cellCol M q n T M.one T)) (by simp [rawBounds])
  rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact le_trans BF HV s _ _ _ hc (hSum _ (by simp [rawBounds]))
  · exact le_trans BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ hh) (hSum _ (by simp [rawBounds,inCol]))
  · exact le_trans BF HV s _ _ _ (head_col_mono BF HV s q n T M.zero S.h0 (BF.B9 _) h0T)
      (hSum _ (by simp [rawBounds]))
  · exact le_trans BF HV s _ _ _ (head_col_mono BF HV s q n T M.one S.h1 (le_refl BF _) h1T)
      (hSum _ (by simp [rawBounds]))
  · exact le_trans BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ hlT) (hSum _ (by simp [rawBounds,outLenCol]))
  · exact le_trans BF HV s _ _ _ (le_suc BF _ _ hC0) hCb
  · exact le_trans BF HV s _ _ _ (suc_le_suc BF _ _ hC0) hCb
  · exact le_trans BF HV s _ _ _ (le_suc BF _ _ hC1) hCb
  · exact le_trans BF HV s _ _ _ (suc_le_suc BF _ _ hC1) hCb

theorem field_raw_bound (q n T y p extra : M.Num) (S : Selector M) (P : Plan M)
    (hs : FieldPlan M q n T y p extra S P) : M.le y (rawWidth M q n T) := by
  have hSum (v : M.Num) (hv : v∈rawBounds M q n T) : M.le v (rawWidth M q n T) := sumM_bound BF HV s v _ hv
  have hCb := hSum (suc M (cellCol M q n T M.one T)) (by simp [rawBounds])
  rcases hs with ⟨h,_⟩|⟨j,hj,rfl,_⟩|⟨j,hj,rfl,_⟩|⟨j,hj,rfl,_⟩|
    ⟨j,hj,k,hk,rfl,_⟩|⟨j,hj,k,hk,rfl,_⟩|⟨j,hj,rfl,_⟩|⟨j,hj,rfl,_⟩
  · exact le_trans BF HV s _ _ _ h (hSum _ (by simp [rawBounds]))
  · exact le_trans BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ hj) (hSum _ (by simp [rawBounds,inCol]))
  · exact le_trans BF HV s _ _ _ (head_col_mono BF HV s q n T M.zero j (BF.B9 _) hj) (hSum _ (by simp [rawBounds]))
  · exact le_trans BF HV s _ _ _ (head_col_mono BF HV s q n T M.one j (le_refl BF _) hj)
      (hSum _ (by simp [rawBounds]))
  · have h := add_mono2 BF HV s _ _ _ _ (cell_col_mono BF HV s q n T M.zero j (BF.B9 _) hj) hk
    exact le_trans BF HV s _ _ _ h hCb
  · have h := add_mono2 BF HV s _ _ _ _ (cell_col_mono BF HV s q n T M.one j (le_refl BF _) hj) hk
    exact le_trans BF HV s _ _ _ h hCb
  · exact le_trans BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ hj) (hSum _ (by simp [rawBounds,outLenCol]))
  · exact le_trans BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ (add_le_add_left BF HV s _ _ _ hj))
      (hSum _ (by simp [rawBounds,outBitCol]))

theorem full_native_width (q n T z y p : M.Num) (F : M.Str) (C : Code)
    (hy : M.le y (rawWidth M q n T)) (hp : M.le p M.one) :
    let B:=rawWidth M q n T
    let g:=fullWidth M B
    ∀ S,StaticSelected M q n T z F S→SelectorBound M B S ∧
      (∀ x p,M.le p M.one→Req M q n T S x (p=M.zero)→
        M.le x g ∧ strict M (literalKey M x p) g) ∧
      (∀ P extra,PlanFor M C n S P→FieldPlan M q n T y p extra S P→
        M.le extra g ∧ strict M (clauseKey M S extra) g) := by
  let B:=rawWidth M q n T
  have hSum (v : M.Num) (hv : v∈rawBounds M q n T) : M.le v B := sumM_bound BF HV s v _ hv
  exact full_width_bound BF HV s B q n T z y p F C
    (hSum _ (by simp [rawBounds])) (hSum _ (by simp [rawBounds]))
    (hSum _ (by simp [rawBounds])) (hSum _ (by simp [rawBounds]))
    hy hp (fun S hs x b hr=>req_raw_bound BF HV s q n T z F S hs x b hr)

end ATGPaperIIINativeRawWidth
#print axioms ATGPaperIIINativeRawWidth.sumM_bound
#print axioms ATGPaperIIINativeRawWidth.head_col_mono
#print axioms ATGPaperIIINativeRawWidth.cell_col_mono
#print axioms ATGPaperIIINativeRawWidth.req_raw_bound
#print axioms ATGPaperIIINativeRawWidth.field_raw_bound
#print axioms ATGPaperIIINativeRawWidth.full_native_width
