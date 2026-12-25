import PaperIPumpingDenseRank1075

/-! Actual old-language V0 comprehension of the dense rank map and
its inverse. Both are bounded by the exact rank×row rectangle. -/
namespace PaperI.DenseRank1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 2000000

def rankBit (reverse:Bool):Formula:=
  let r:=free (if reverse then 1 else 0)
  let u:=free (if reverse then 0 else 1)
  (PaperI.NativeFormula.and (bit r 0) (atRow (succ (free 2)) r u 1)) 0

theorem rank_bit_sem (M:Model)(h r u:M.Num)(X C:M.Str)(rev:Bool):
    Eval M (rectEnv (if rev then u else r) (if rev then r else u) (fun _=>h))
      (pairEnv X C) (rankBit rev)↔M.bit r X∧row M (suc M h) r u C:=by
  cases rev <;>rfl

variable {M:Model}(F:BasicFacts M)(B:Satisfies M V0.Axiom)(S:SEnv M)
include F B S

theorem inverse_rank_table {h v:M.Num}{X C:M.Str}(HC:CountRows M h X C)
    (hv:CountAt M h h v C):
    ∃ Z:M.Str,M.le (M.length Z) (M.mul v h)∧
      (∀ u,strict M u v→OneHot M h u Z)∧
      ∀ u r,strict M u v→strict M r h→
        (row M h u r Z↔M.bit r X∧CountAt M h r u C):=by
  obtain ⟨Z,hL,hR⟩:=rect_emit F B S v h (fun _=>h) (pairEnv X C) (rankBit true)
  have hEq (u r:M.Num)(hu:strict M u v)(hr:strict M r h):
      row M h u r Z↔M.bit r X∧CountAt M h r u C:=by
    rw [hR _ _ hu hr,show Eval M (rectEnv u r (fun _=>h)) (pairEnv X C) (rankBit true)↔_
      from rank_bit_sem M h r u X C true]
    have hh:strict M u (suc M h):=(F.B11 _ _).mp
      (le_trans F B S _ _ _ hu.1 ((F.B11 _ _).mpr hv.1))
    simp only [CountAt,hh,true_and]
  refine ⟨Z,hL,?_,hEq⟩
  intro u hu
  obtain ⟨r,hr,hB,hC⟩:=rank_surjective F B S HC (le_refl F _) hv hu
  refine ⟨r,hr,(hEq u r hu hr).mpr ⟨hB,hC⟩,?_⟩
  intro r' hr' hR'
  obtain ⟨hb',hc'⟩:=(hEq u r' hu hr').mp hR'
  exact active_rank_injective F B S HC hr'.1 hr.1 hb' hB hc' hC rfl

theorem forward_rank_table {h v:M.Num}{X C:M.Str}(HC:CountRows M h X C)
    (hv:CountAt M h h v C):
    ∃ Z:M.Str,M.le (M.length Z) (M.mul h v)∧
      (∀ r,strict M r h→M.bit r X→OneHot M v r Z)∧
      ∀ r u,strict M r h→strict M u v→
        (row M v r u Z↔M.bit r X∧CountAt M h r u C):=by
  obtain ⟨Z,hL,hR⟩:=rect_emit F B S h v (fun _=>h) (pairEnv X C) (rankBit false)
  have hEq (r u:M.Num)(hr:strict M r h)(hu:strict M u v):
      row M v r u Z↔M.bit r X∧CountAt M h r u C:=by
    rw [hR _ _ hr hu,show Eval M (rectEnv r u (fun _=>h)) (pairEnv X C) (rankBit false)↔_
      from rank_bit_sem M h r u X C false]
    have hh:strict M u (suc M h):=(F.B11 _ _).mp
      (le_trans F B S _ _ _ hu.1 ((F.B11 _ _).mpr hv.1))
    simp only [CountAt,hh,true_and]
  refine ⟨Z,hL,?_,hEq⟩
  intro r hr hb
  obtain ⟨u,hu⟩:=count_exists F B S HC hr.1
  have huv:=active_rank_lt F B S HC (le_refl F _) hr hb hu hv
  refine ⟨u,huv,(hEq r u hr huv).mpr ⟨hb,hu⟩,?_⟩
  intro u' hu' hU'
  exact count_unique F B S HC hr.1 ((hEq r u' hr hu').mp hU').2 hu

#print axioms rank_bit_sem
#print axioms inverse_rank_table
#print axioms forward_rank_table
end
end PaperI.DenseRank1075
