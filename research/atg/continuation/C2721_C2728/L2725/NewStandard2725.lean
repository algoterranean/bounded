import NewClosure2725
namespace ATG.PAResearch.L2725
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589
open ATG.PAResearch.L2717 ATG.PAResearch.L2701 ATG.PAResearch.L2709 ATG.PAResearch.L2669 ATG.PAResearch.L2677
open Arithmetic (feval)
open ATG.PAResearch.L2693 (std_ltP)
set_option maxHeartbeats 3500000
local notation "N" => StandardNat
local notation "P" => StandardNat_PA
local notation "C" => core_of_literal_PA N P


theorem oldTrace_embeds (A:Arithmetic.{0})(PM:ModelsPA A){n a b:A.α}
    (h:TraceRel A PM n a b):NewTraceRel A PM n a b:=by
  intro k hk
  rcases h k hk with hu|hu
  · exact Or.inl (Or.inl hu)
  · exact Or.inr hu

theorem oldProv_embeds (A:Arithmetic.{0})(PM:ModelsPA A){c:A.α}
    (h:ProvRel A PM c):NewProvRel A PM c:=by
  obtain ⟨n,a,b,h,he⟩:=h
  exact ⟨n,a,b,oldTrace_embeds A PM h,he⟩
theorem new_trace_to_proof {n a b:Nat} (ht:NewTraceRel N P n a b) :
    ∀k:Nat,k≤n→∃f:DFormula,gnumDF f=betaM N P a b k∧Nonempty (PAProofPlus f):=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih=>
    intro hk
    have hh:=ht k ((std_leP _ _).mpr hk)
    rcases hh with h|h|h|h
    · rcases h with h|h
      · obtain ⟨l,f,hl,he⟩:=(leafRel_standard _).mp h
        exact ⟨f,he,checkLinePlus_sound (prev:=[]) (by simp [checkedPlus]) l hl⟩
      · obtain ⟨f,hf,⟨p⟩⟩:=arithLeaf_standard _ h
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

theorem new_standard_trace_iff (f:DFormula):NewProvRel N P (gnumDF f)↔Nonempty (PAProofPlus f):=by
  constructor
  · rintro ⟨n,a,b,h,he⟩
    obtain ⟨g,hg,⟨p⟩⟩:=new_trace_to_proof h n (by omega)
    have ef:g=f:=gnum_inj (hg.trans he)
    subst g;exact ⟨p⟩
  · rintro ⟨p⟩;exact oldProv_embeds N P (proof_to_trace p)

theorem new_standard_trace_numeric_iff (f:DFormula):
    NewProvRel N P (gnumDF f)↔∃p,numericProofPlus p (gnumDF f)=true:=by
  rw [new_standard_trace_iff,numericProofPlus_iff]

theorem new_standard_trace_hilbert_iff (f:DFormula):
    NewProvRel N P (gnumDF f)↔Nonempty (HilbertPA f):=by
  rw [new_standard_trace_iff,plus_hilbert_iff]

#print axioms oldProv_embeds
#print axioms new_trace_to_proof
#print axioms new_standard_trace_numeric_iff
#print axioms new_standard_trace_hilbert_iff
end ATG.PAResearch.L2725
