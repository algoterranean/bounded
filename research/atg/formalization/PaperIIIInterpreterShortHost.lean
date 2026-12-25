import PaperIIIInterpreterScaleMCVP
import PaperIIIInterpreterHost

namespace ATGPaperIIIInterpreterShortHost
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanBlock
open ATGPaperIIINativePhysicalCover ATGPaperIIIInterpreterHost ATGPaperIIIInterpreterGrant

/-- Two genuine tautology hosts from exactly the same data word, with
    possibly different block counts, agree at every raw position within
    the shorter host. This includes nonstandard positions. -/
theorem short_host_agree (M : Model) (HV : Satisfies M V0.Axiom) (r x : M.Num)
    (X F G : M.Str) (hrx : M.le r x) (HF : HostSem M r F X) (HG : HostSem M x G X) :
    ∀ j,strict M j (M.mul (nv M 24) r)→(M.bit j F ↔ M.bit j G) := by
  let BF:=basic_facts M HV (fun _=>X)
  intro j hj
  obtain ⟨q,_,s,_,H⟩:=divmod_total BF HV (fun _=>X) j (nv M 24) (nv_strict BF 0 24 (by decide))
  have hq:=divmod_quotient_bound BF HV (fun _=>X) _ _ _ _ _ H hj
  obtain ⟨k,hk,rfl⟩:=numeral_strict_exhaust BF s 24 H.2
  have hQ:=strict_le_trans BF HV (fun _=>X) _ _ _ hq hrx
  have hEq : j=posM M q k := H.1
  rw [hEq]
  exact (host_full_bits M HV r F X HF q hq k hk).trans
    (host_full_bits M HV x G X HG q hQ k hk).symm

/-- At a head strictly before the shorter right sentinel, the actual
    read-only input symbol is unchanged by extending the genuine host. -/
theorem symbol_short_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (n n' h a : M.Num) (F G : M.Str) (hn : M.le n n') (hh : strict M h (suc M n))
    (H : ∀ j,strict M j n→(M.bit j F↔M.bit j G)) :
    symbolM M n F h a ↔ symbolM M n' G h a := by
  let BF:=basic_facts M HV s
  have hh' : strict M h (suc M n') := strict_le_trans BF HV s _ _ _ hh (suc_le_suc BF _ _ hn)
  constructor
  · intro hS
    rcases hS with hL|hR|⟨j,hj,hj',he,hA⟩
    · exact Or.inl hL
    · exact False.elim (hh.2 hR.1)
    · have hJ:=strict_le_trans BF HV s _ _ _ hj' hn
      refine Or.inr (Or.inr ⟨j,hJ.1,hJ,he,?_⟩)
      rw [←H j hj'];exact hA
  · intro hS
    rcases hS with hL|hR|⟨j,hj,hj',he,hA⟩
    · exact Or.inl hL
    · exact False.elim (hh'.2 hR.1)
    · have hJ : strict M j n := by
        rw [he] at hh
        exact ⟨le_of_suc_le_suc BF _ _ hh.1,fun e=>hh.2 (congrArg (suc M) e)⟩
      refine Or.inr (Or.inr ⟨j,hJ.1,hJ,he,?_⟩)
      rw [H j hJ];exact hA

/-- Input moves at a head strictly before the shorter right sentinel
    coincide for both host lengths, even if moving onto that sentinel
    in the last represented row. -/
theorem move_short_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (lim lim' h h' a : M.Num) (hl : M.le lim lim') (hh : strict M h lim) :
    inputMoveM M h h' a lim ↔ inputMoveM M h h' a lim' := by
  let BF:=basic_facts M HV s
  have hh' := strict_le_trans BF HV s _ _ _ hh hl
  constructor
  · rintro (H|H|⟨ha,⟨he,_⟩|⟨_,he⟩⟩)
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact False.elim (hh.2 he)
    · exact Or.inr (Or.inr ⟨ha,Or.inr ⟨hh',he⟩⟩)
  · rintro (H|H|⟨ha,⟨he,_⟩|⟨_,he⟩⟩)
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact False.elim (hh'.2 he)
    · exact Or.inr (Or.inr ⟨ha,Or.inr ⟨hh,he⟩⟩)

/-- A true one-step input move at time i cannot exceed i+1. -/
theorem input_one_step_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (i h h' a lim : M.Num) (hh : M.le h i) (H : inputMoveM M h h' a lim) :
    M.le h' (suc M i) := by
  let BF:=basic_facts M HV s
  rcases H with ⟨_,⟨_,rfl⟩|he⟩|⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩
  · exact BF.B9 _
  · have hl : M.le h' h := by rw [he];exact le_suc BF _ _ (le_refl BF _)
    exact le_suc BF _ _ (le_trans BF HV s _ _ _ hl hh)
  · exact le_suc BF _ _ hh
  · exact le_suc BF _ _ hh
  · exact suc_le_suc BF _ _ hh

end ATGPaperIIIInterpreterShortHost
#print axioms ATGPaperIIIInterpreterShortHost.short_host_agree
#print axioms ATGPaperIIIInterpreterShortHost.symbol_short_transfer
#print axioms ATGPaperIIIInterpreterShortHost.move_short_transfer
#print axioms ATGPaperIIIInterpreterShortHost.input_one_step_bound
