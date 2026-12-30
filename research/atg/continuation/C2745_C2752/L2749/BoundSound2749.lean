import BoundSynthesis2749
namespace ATG.PAResearch.L2749
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2669 ATG.PAResearch.L2677
open Arithmetic (feval push)
set_option maxHeartbeats 3000000
local notation "N" => StandardNat
local notation "P" => StandardNat_PA

theorem plus_semValid {f:DFormula}(h:Nonempty (PAProofPlus f)):SemValid f:=by
  obtain ⟨p⟩:=h
  exact fun A M ρ=>paProofPlus_sound A M p ρ

theorem hilbert_semValid {f:DFormula}(h:Nonempty (HilbertPA f)):SemValid f:=by
  obtain ⟨p⟩:=h
  exact plus_semValid (hilbert_embeds p)

-- Unconditional semantic soundness of the NEW standard checker. Its
-- two additional bounded schemas are proved valid in EVERY literal PA
-- model, even though the explicit Hilbert derivations remain unverified.
theorem bound_new_leaf_sound (c:Nat)(h:BoundNewLeafRel N P c):∃f:DFormula,gnumDF f=c∧SemValid f:=by
  rcases h with h|h
  · rcases h with h|h
    · rcases h with h|h
      · rcases h with h|h
        · rcases h with h|h
          · obtain ⟨l,f,hl,he⟩:=(leafRel_standard _).mp h
            exact ⟨f,he,plus_semValid (checkLinePlus_sound (prev:=[]) (by simp [checkedPlus]) l hl)⟩
          · obtain ⟨f,hf,hp⟩:=arithLeaf_standard _ h
            exact ⟨f,hf,hilbert_semValid hp⟩
        · obtain ⟨f,hf,hp⟩:=eqLeaves_standard _ h
          exact ⟨f,hf,hilbert_semValid hp⟩
      · obtain ⟨f,hf,hp⟩:=propProofLeaf_standard _ h
        exact ⟨f,hf,hilbert_semValid hp⟩
    · obtain ⟨f,hf,hp⟩:=quantLeaf_standard _ h
      exact ⟨f,hf,hilbert_semValid hp⟩
  · exact boundedLeaf_standard_valid _ h

theorem bound_trace_sound {n a b:Nat}(ht:BoundProofTraceRel N P n a b):
    ∀k:Nat,k≤n→∃f:DFormula,gnumDF f=betaM N P a b k∧SemValid f:=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih=>
    intro hk
    have hh:=ht k ((std_leP _ _).mpr hk)
    rcases hh with h|h|h|h
    · exact bound_new_leaf_sound _ h
    · obtain ⟨i,j,x,hi,hj,he1,he2⟩:=h
      have hi':Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
      have hj':Nat.lt j k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hj
      obtain ⟨u,hu,hpu⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      obtain ⟨v,hv,hpv⟩:=ih j hj' (Nat.le_trans (Nat.le_of_lt hj') hk)
      obtain ⟨f,g,rfl,hf,hg⟩:=imp_shape (hu.trans he1)
      have hvf:v=f:=gnum_inj (hv.trans he2 |>.trans hf.symm)
      subst v
      exact ⟨g,hg,fun A M ρ=>hpu A M ρ (hpv A M ρ)⟩
    · obtain ⟨i,x,hi,he,hy⟩:=h
      have hi':Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
      obtain ⟨f,hf,hp⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      refine ⟨.all f,?_,fun A M ρ x=>hp A M (push x ρ)⟩
      rw [←allM_std,hf,he,←hy]
    · obtain ⟨i,x,y,hi,he,hy⟩:=h
      have hi':Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
      obtain ⟨u,hu,hp⟩:=ih i hi' (Nat.le_trans (Nat.le_of_lt hi') hk)
      obtain ⟨f,g,rfl,hf,hg⟩:=imp_shape (hu.trans he)
      refine ⟨.imp (.neg g) (.neg f),?_,fun A M ρ hn hx=>hn (hp A M ρ hx)⟩
      rw [←impM_std,←negM_std,←negM_std,hf,hg,←hy]

theorem bound_standard_sound (f:DFormula)(h:BoundProvRel N P (gnumDF f)):SemValid f:=by
  obtain ⟨n,a,b,ht,he⟩:=h
  obtain ⟨g,hg,hv⟩:=bound_trace_sound ht n (by omega)
  have hf:g=f:=gnum_inj (hg.trans he)
  simpa [hf] using hv

#print axioms bound_new_leaf_sound
#print axioms bound_trace_sound
#print axioms bound_standard_sound
end ATG.PAResearch.L2749
