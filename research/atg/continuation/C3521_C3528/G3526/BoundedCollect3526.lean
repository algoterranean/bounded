import SharpTransfer3526
import Comprehension3510

namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVBoundedInduction
open ATG.TwoSorted ATG.BinaryPVLiteralGrammar
noncomputable section
set_option maxHeartbeats 3500000

-- Finite old bounded formulas, with an actual paid carrier dominating
-- the mapped parameters and a genuine varying index in magnitude form.
-- No induction or V0 comprehension assumption.
theorem mapped_bounded_collect {P:Structure}(HU:UOpen P)(H:SmallFacts P)
    {n:Nat}(p:Formula)(a b:Map (n+1))(c C:Term n)(x:Env P n)
    (v:NEnv (lenModel P H))(s:SEnv (lenModel P H))
    (Bnd:(lenModel P H).Num)
    (hB:value P (len c) x=Bnd.val)
    (ha:∀j:(lenModel P H).Num,(lenModel P H).le j Bnd→∀i,
      value P (a i) (extend j.val x)=(ATG.TwoSorted.push j v i).val)
    (hb:∀j:(lenModel P H).Num,(lenModel P H).le j Bnd→
      sEnv (lenBridge P H) (extend j.val x) b=s)
    (hC:∀j:(lenModel P H).Num,(lenModel P H).le j Bnd→∀i,
      (lenModel P H).le (ATG.TwoSorted.push j v i) ((lenBridge P H).num (value P C x)))
    (hs:∀i,(lenModel P H).le ((lenModel P H).length (s i)) ((lenBridge P H).num (value P C x))):
    ∃z:(lenModel P H).Str,(lenModel P H).le ((lenModel P H).length z) Bnd ∧
      ∀j:(lenModel P H).Num,(lenModel P H).le j Bnd ∧ j≠Bnd→
        ((lenModel P H).bit j z↔Eval (lenModel P H) (ATG.TwoSorted.push j v) s p):=by
  let M:=lenModel P H
  let B:=lenBridge P H
  let N:=normalize a b (budgetCarrier p (weaken C)) p
  obtain ⟨q,hq⟩:=sharp_surj (normalize_sharp p a b (budgetCarrier p (weaken C)))
  let Z:=value P (collect q c) x
  refine ⟨Z,?_,?_⟩
  · have hh:=collect_bound_model HU q c x
    rw [hB] at hh
    exact hh
  · intro j hj
    have hne:j.val≠Bnd.val:=fun h=>hj.2 (Subtype.ext h)
    have ht:=collect_bit_model HU q c x j.val
    have hbit:Holds P (extend j.val x) (embedOpen (bitTest (weaken (collect q c)) (.var 0)))↔M.bit j Z:=by
      change value P (.app ATG.BinaryPVGrammarBits.bitCode ![weaken (collect q c),.var 0]) (extend j.val x)=
        value P one (extend j.val x)↔_
      rw [value_bit,value_weaken,value_one]
      rfl
    rw [hbit,hB,hq] at ht
    have hnorm:Within M (B.num (value P (budgetCarrier p (weaken C)) (extend j.val x)))
        (ATG.TwoSorted.push j v) (sEnv B (extend j.val x) b) p:=by
      rw [hb j hj.1]
      have hc:∀i,M.le (ATG.TwoSorted.push j v i) (B.num (value P (weaken C) (extend j.val x))):=by
        intro i;rw [value_weaken];exact hC j hj.1 i
      have hs':∀i,M.le (M.length (s i)) (B.num (value P (weaken C) (extend j.val x))):=by
        intro i;rw [value_weaken];exact hs i
      have hpre:=budget_within M (UOpen_order HU H) p _ _ _ hc hs'
      have hdom:=budgetCarrier_dom B (UOpen_order HU H) (UOpen_carriers HU H) p (extend j.val x) (weaken C)
        (B.num (value P (weaken C) (extend j.val x))) ((UOpen_order HU H).refl _)
      exact within_mono M (UOpen_order HU H) p _ _ _ _ hdom hpre
    have hN:=normalize_exact B (numeric_down P H) (UOpen_order HU H).trans p (extend j.val x)
      a b (budgetCarrier p (weaken C)) (ATG.TwoSorted.push j v) (ha j hj.1) hnorm
    rw [hb j hj.1] at hN
    exact ht.trans ⟨fun h=>hN.mp h.2,fun h=>⟨⟨hj.1,hne⟩,hN.mpr h⟩⟩

#print axioms mapped_bounded_collect
end
end G3510
