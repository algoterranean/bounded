import PaperIIIInterpreterGrant

namespace ATGPaperIIIInterpreterHost
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIIGenericScanBlock ATGPaperIIIModNative ATGPaperIIIGenericScanGlobal ATGPaperIIITrace ATGPaperIIINativeScanFormula
open ATGPaperIIIGenericScanHost ATGPaperIIIInterpreterGrant
set_option linter.unusedSimpArgs false

/-- Decode every actual raw bit of the supplied B host, not a generated
    alternate host: this follows from the single full old-language hostCheck. -/
theorem host_full_bits (M : Model) (HV : Satisfies M V0.Axiom) (x : M.Num) (F X : M.Str)
    (he : HostSem M x F X) :
    ∀ j,strict M j x→∀ k<24,
      (M.bit (posM M j k) F ↔ blockBit (readBit M X j) k=true) := by
  classical
  let s : SEnv M := fun _=>X
  let BF:=basic_facts M HV s
  obtain ⟨_,_,H⟩:=he
  intro j hj k hk
  have hpos := pos_bound M HV s j x hj k hk
  have H' := H (posM M j k) hpos.1
  simp only [hostMatrix,existsN,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,add,mul,numeral,free,Eval,evalTerm,push,evalNatTerm_generic,pairEnv,Nat.one_ne_zero,if_true,if_false] at H'
  have hm (v : Bool) : k∈hostBit v ↔ blockBit v k=true := by
    cases v <;> simp [hostBit,trueIndices,blockBit,clause0_length,clause1_length,hk]
  constructor
  · intro hb
    rcases H'.mp hb with he|⟨i,_,hi,l,hl,he,hdata⟩
    · exact False.elim (hpos.2 he)
    · have hlt : strict M l (nv M 24) := le_strict_trans BF HV s _ _ _ hl (nv_strict BF 23 24 (by decide))
      unfold posM at he
      change M.add (M.mul (nv M 24) j) (nv M k)=M.add (M.mul (nv M 24) i) l at he
      rw [mul_comm BF HV s (nv M 24) j,mul_comm BF HV s (nv M 24) i] at he
      obtain ⟨hij,hkl⟩ := rect_unique BF HV s j i (nv M k) l 24 (nv_strict BF _ _ hk) hlt he
      subst i; subst l
      rcases hdata with ⟨hx,hv⟩|⟨hx,hv⟩
      · rw [fixedOne_model] at hv
        obtain ⟨a,ha,he⟩ := hv
        have he' := (numeral_eq BF _ _).mp he
        subst a
        change M.bit j X at hx
        simpa [readBit,hx] using (hm true).mp ha
      · rw [fixedOne_model] at hv
        obtain ⟨a,ha,he⟩ := hv
        have he' := (numeral_eq BF _ _).mp he
        subst a
        change ¬M.bit j X at hx
        simpa [readBit,hx] using (hm false).mp ha
  · intro hb
    apply H'.mpr
    right
    refine ⟨j,hj.1,hj,nv M k,nv_le BF _ _ (by omega),rfl,?_⟩
    by_cases hx : M.bit j X
    · left
      refine ⟨hx,?_⟩
      rw [fixedOne_model]
      exact ⟨k,(hm true).mpr (by simpa [readBit,hx] using hb),rfl⟩
    · right
      refine ⟨hx,?_⟩
      rw [fixedOne_model]
      exact ⟨k,(hm false).mpr (by simpa [readBit,hx] using hb),rfl⟩

theorem host_full_sensor (M : Model) (HV : Satisfies M V0.Axiom) (x : M.Num) (F X : M.Str)
    (H : HostSem M x F X) (j : M.Num) (hj : strict M j x) :
    M.bit (posM M j 5) F ↔ M.bit j X := by
  classical
  rw [host_full_bits M HV x F X H j hj 5 (by decide),blockBit_sixth]
  simp [readBit]

end ATGPaperIIIInterpreterHost
#print axioms ATGPaperIIIInterpreterHost.host_full_bits
#print axioms ATGPaperIIIInterpreterHost.host_full_sensor
