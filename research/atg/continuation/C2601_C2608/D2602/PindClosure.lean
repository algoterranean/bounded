import ObjectAppend
namespace D2602
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open D2554.Formed D2554.Literal
noncomputable section
set_option maxHeartbeats 3000000
/-- Actual object-formula induction, with only the paid local source law
    and explicit radix term transport. This is a semantic reduction
    in an arbitrary model with the specific literal strict Σ₁ᵇ PIND
    instance; it is NOT a proof that RadixLaws/LocalSource follow from
    bare S₂. -/
theorem source_chain_from_pind (M:Structure)(A:RadixLaws M)(raw s t:M.Carrier)
    (H:LocalSource M raw s t)
    (hp:Holds M ![s,raw,t] guardPind):
    ∀ x:M.Carrier,Holds M ![x,s,raw,t] guardTable:=by
  have hb:Holds M ![s,raw,t] (instanceOf guardTable z):=by
    apply (holds_instance M _ _ _).mpr
    have henv:extend (value M (z:Term 3) ![s,raw,t]) ![s,raw,t]=![zeroVal M,s,raw,t]:=by
      rw [zero_value];funext i
      cases i using Fin.cases with
      | zero=>rfl
      | succ i=>cases i using Fin.cases with
        | zero=>rfl
        | succ i=>cases i using Fin.cases with
          | zero=>rfl
          | succ i=>rw [Fin.eq_zero i];rfl
    rw [henv]
    exact (guardTable_sem M _ _ _ _).mpr ⟨zeroVal M,A.baseBound s t,fun _=>actual_chain_base M A raw s⟩
  have hs:Holds M ![s,raw,t] (.all (.imp guardParent guardTable)):=by
    intro x hx
    have e:extend x (![s,raw,t]:Env M 3)=![x,s,raw,t]:=by
      funext i;cases i using Fin.cases with
      | zero=>rfl
      | succ i=>cases i using Fin.cases with
        | zero=>rfl
        | succ i=>cases i using Fin.cases with
          | zero=>rfl
          | succ i=>rw [Fin.eq_zero i];rfl
    have hsub:envSub M (extend x (![s,raw,t]:Env M 3))
        (Fin.cases (ms (.var 0) one) (fun j=>.var j.succ))=![halfM M x,s,raw,t]:=by
      funext i
      cases i using Fin.cases with
      | zero=>
        change value M (ms (.var 0) one) (extend x (![s,raw,t]:Env M 3))=value M (ms (.var 0) one:Term 1) (fun _=>x)
        rw [D2554.Literal.half_value M (extend x (![s,raw,t]:Env M 3)) (.var 0)]
        rw [D2554.Literal.half_value M (fun _ : Fin 1=>x) (.var 0)]
        rfl
      | succ i=>cases i using Fin.cases with
        | zero=>rfl
        | succ i=>cases i using Fin.cases with
          | zero=>rfl
          | succ i=>rw [Fin.eq_zero i];rfl
    have hh:= (holds_subst M guardTable _ _).mp hx
    rw [hsub] at hh
    rw [e]
    exact guarded_step M A raw s t H x hh
  intro x
  have h:=hp hb hs x
  exact h

#print axioms source_chain_from_pind
end
end D2602
