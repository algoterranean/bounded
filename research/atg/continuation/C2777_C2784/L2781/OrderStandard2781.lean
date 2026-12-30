import OrderClosure2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589
open ATG.PAResearch.L2765 ATG.PAResearch.L2757 ATG.PAResearch.L2749 ATG.PAResearch.L2741 ATG.PAResearch.L2733 ATG.PAResearch.L2725 ATG.PAResearch.L2717 ATG.PAResearch.L2701 ATG.PAResearch.L2709 ATG.PAResearch.L2669 ATG.PAResearch.L2677
open Arithmetic (feval)
open ATG.PAResearch.L2693 (std_ltP)
set_option maxHeartbeats 3500000
local notation "N" => StandardNat
local notation "P" => StandardNat_PA
local notation "C" => core_of_literal_PA N P


theorem subTrace_embeds (A:Arithmetic.{0})(PM:ModelsPA A){n a b:A.α}
    (h:SubProofTraceRel A PM n a b):OrderProofTraceRel A PM n a b:=by
  intro k hk
  rcases h k hk with hu|hu
  · exact Or.inl (Or.inl hu)
  · exact Or.inr hu

theorem subProv_embeds (A:Arithmetic.{0})(PM:ModelsPA A){c:A.α}
    (h:SubProvRel A PM c):OrderProvRel A PM c:=by
  obtain ⟨n,a,b,h,he⟩:=h
  exact ⟨n,a,b,subTrace_embeds A PM h,he⟩
theorem order_trace_to_proof {n a b:Nat} (ht:OrderProofTraceRel N P n a b) :
    ∀k:Nat,k≤n→∃f:DFormula,gnumDF f=betaM N P a b k∧Nonempty (PAProofPlus f):=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih=>
    intro hk
    have hh:=ht k ((std_leP _ _).mpr hk)
    rcases hh with h|h|h|h
    · rcases h with h|h
      · rcases h with h|h
        · rcases h with h|h
          · rcases h with h|h
            · rcases h with h|h
              · rcases h with h|h
                · rcases h with h|h
                  · rcases h with h|h
                    · rcases h with h|h
                      · rcases h with h|h
                        · obtain ⟨l,f,hl,he⟩:=(leafRel_standard _).mp h
                          exact ⟨f,he,checkLinePlus_sound (prev:=[]) (by simp [checkedPlus]) l hl⟩
                        · obtain ⟨f,hf,⟨p⟩⟩:=arithLeaf_standard _ h
                          exact ⟨f,hf,hilbert_embeds p⟩
                      · obtain ⟨f,hf,⟨p⟩⟩:=eqLeaves_standard _ h
                        exact ⟨f,hf,hilbert_embeds p⟩
                    · obtain ⟨f,hf,⟨p⟩⟩:=propProofLeaf_standard _ h
                      exact ⟨f,hf,hilbert_embeds p⟩
                  · obtain ⟨f,hf,⟨p⟩⟩:=quantLeaf_standard _ h
                    exact ⟨f,hf,hilbert_embeds p⟩
                · obtain ⟨f,hf,⟨p⟩⟩:=boundedLeaf_standard_hilbert actual_bounded_schemas _ h
                  exact ⟨f,hf,hilbert_embeds p⟩
              · obtain ⟨f,hf,⟨p⟩⟩:=boundedDual_standard _ h
                exact ⟨f,hf,hilbert_embeds p⟩
            · obtain ⟨f,hf,⟨p⟩⟩:=witnessLeaf_standard _ h
              exact ⟨f,hf,hilbert_embeds p⟩
          · obtain ⟨f,hf,⟨p⟩⟩:=generalLeaf_standard _ h
            exact ⟨f,hf,hilbert_embeds p⟩
        · obtain ⟨f,hf,⟨p⟩⟩:=genEqSub_standard _ h
          exact ⟨f,hf,hilbert_embeds p⟩
      · obtain ⟨f,hf,⟨p⟩⟩:=orderLeaves_standard _ h
        exact ⟨f,hf,hilbert_embeds p⟩
    · obtain ⟨i,j,x,hi,hj,he1,he2⟩:=h
      have hi':Nat.lt i k:=(std_ltP _ _).mp hi
      have hj':Nat.lt j k:=(std_ltP _ _).mp hj
      obtain ⟨u,hu,⟨pu⟩⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      obtain ⟨v,hv,⟨pv⟩⟩:=ih j hj' (Nat.le_trans (Nat.le_of_lt hj') hk)
      obtain ⟨f,g,rfl,hf,hg⟩:=imp_shape (hu.trans he1)
      have hvf:v=f:=gnum_inj (hv.trans he2 |>.trans hf.symm)
      subst v
      exact ⟨g,hg,⟨.mp pu pv⟩⟩
    · obtain ⟨i,x,hi,he,hy⟩:=h
      have hi':Nat.lt i k:=(std_ltP _ _).mp hi
      obtain ⟨f,hf,⟨p⟩⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      refine ⟨.all f,?_,⟨.all_intro p⟩⟩
      rw [←allM_std,hf,he,←hy]
    · obtain ⟨i,x,y,hi,he,hy⟩:=h
      have hi':Nat.lt i k:=(std_ltP _ _).mp hi
      obtain ⟨u,hu,⟨p⟩⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      obtain ⟨f,g,rfl,hf,hg⟩:=imp_shape (hu.trans he)
      refine ⟨.imp (.neg g) (.neg f),?_,⟨.contra f g p⟩⟩
      rw [←impM_std,←negM_std,←negM_std,hf,hg,←hy]

theorem order_standard_trace_iff (f:DFormula):OrderProvRel N P (gnumDF f)↔Nonempty (PAProofPlus f):=by
  constructor
  · rintro ⟨n,a,b,h,he⟩
    obtain ⟨g,hg,⟨p⟩⟩:=order_trace_to_proof h n (by omega)
    have ef:g=f:=gnum_inj (hg.trans he)
    subst g;exact ⟨p⟩
  · rintro ⟨p⟩;exact subProv_embeds N P ((sub_standard_trace_iff f).mpr ⟨p⟩)

theorem order_standard_trace_numeric_iff (f:DFormula):
    OrderProvRel N P (gnumDF f)↔∃p,numericProofPlus p (gnumDF f)=true:=by
  rw [order_standard_trace_iff,numericProofPlus_iff]

theorem order_standard_trace_hilbert_iff (f:DFormula):
    OrderProvRel N P (gnumDF f)↔Nonempty (HilbertPA f):=by
  rw [order_standard_trace_iff,plus_hilbert_iff]

#print axioms subProv_embeds
#print axioms order_trace_to_proof
#print axioms order_standard_trace_numeric_iff
#print axioms order_standard_trace_hilbert_iff
end ATG.PAResearch.L2781
