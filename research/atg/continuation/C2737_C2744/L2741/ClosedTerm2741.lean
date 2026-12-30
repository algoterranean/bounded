import QFProof2741
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2589
open ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Stronger standard guard extraction: syntax has no free variables.
inductive ClosedTerm:PATerm→Type
| zero:ClosedTerm .zero
| succ {t}:ClosedTerm t→ClosedTerm (.succ t)
| add {s t}:ClosedTerm s→ClosedTerm t→ClosedTerm (.add s t)
| mul {s t}:ClosedTerm s→ClosedTerm t→ClosedTerm (.mul s t)

theorem closed_subst {t:PATerm}(h:ClosedTerm t)(σ:TS):substT σ t=t:=by
  induction h <;> simp_all [substT]
theorem closed_lift {t:PATerm}(h:ClosedTerm t):liftT t=t:=by
  induction h <;> simp_all [liftT]

theorem guard_standard_closed (c:Nat)(h:TermGuard StandardNat StandardNat_PA c):
    ∃t:PATerm,gnumTerm t=c∧Nonempty (ClosedTerm t):=by
  obtain ⟨n,a,b,htrace,hc⟩:=h
  let N:=StandardNat;let Pn:=StandardNat_PA
  have hs (k:Nat)(hk:k≤n):∃t:PATerm,gnumTerm t=betaM N Pn a b k∧Nonempty (ClosedTerm t):=by
    induction k using Nat.strong_induction_on with
    | h k ih=>
      have h:=htrace k ((L2717.std_leP _ _).mpr hk)
      rcases h with h|⟨i,hi,he⟩|⟨i,j,hi,hj,he⟩|⟨i,j,hi,hj,he⟩
      · exact ⟨.zero,h.symm,⟨.zero⟩⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        obtain ⟨t,ht,⟨hcl⟩⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk)
        exact ⟨.succ t,(congrArg (succCodeM N) ht).trans he.symm,⟨.succ hcl⟩⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        have hjl:Nat.lt j k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hj
        obtain ⟨u,hu,⟨hcl⟩⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk)
        obtain ⟨v,hv,⟨hcl'⟩⟩:=ih j hjl (Nat.le_trans (Nat.le_of_lt hjl) hk)
        exact ⟨.add u v,(congrArg₂ (addCodeM N) hu hv).trans he.symm,⟨.add hcl hcl'⟩⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        have hjl:Nat.lt j k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hj
        obtain ⟨u,hu,⟨hcl⟩⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk)
        obtain ⟨v,hv,⟨hcl'⟩⟩:=ih j hjl (Nat.le_trans (Nat.le_of_lt hjl) hk)
        exact ⟨.mul u v,(congrArg₂ (mulCodeM N) hu hv).trans he.symm,⟨.mul hcl hcl'⟩⟩
  obtain ⟨t,ht,hcl⟩:=hs n (Nat.le_refl n)
  exact ⟨t,ht.trans hc,hcl⟩

#print axioms closed_subst
#print axioms closed_lift
#print axioms guard_standard_closed
end ATG.PAResearch.L2741
