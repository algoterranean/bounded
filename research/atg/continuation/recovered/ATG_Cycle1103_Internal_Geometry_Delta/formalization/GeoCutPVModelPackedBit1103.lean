import GeoCutPVModelPacked1103

/-! The actual packed comprehension output has the requested bit at every
represented index, and zero beyond its clock length. The fixed-index proof
uses open PIND and does not quantify over predicates in the induction axiom. -/
namespace ATG.GeoCutPVModelPackedBit1103
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVGrammarBits
open ATG.BinaryPVComprehension ATG.BinaryPVCompare
open ATG.GeoCutPVInternalCore1100 ATG.GeoCutPVModelArith1101 ATG.GeoCutPVModelOrder1101
open ATG.GeoCutPVModelBool1101 ATG.GeoCutPVModelDouble1101 ATG.GeoCutPVModelLength1101
open ATG.GeoCutPVModelCompareStep1101 ATG.GeoCutPVModelCompareInvariant1101 ATG.GeoCutPVModelRecursion1101
open ATG.GeoCutPVModelClockArith1102 ATG.GeoCutPVModelClockMul1102 ATG.GeoCutPVModelPowerShift1102 ATG.GeoCutPVModelPackShift1103
open ATG.GeoCutPVModelForall1102 ATG.GeoCutPVModelPacked1103 ATG.GeoCutPVModelCompareLoop1101
noncomputable section
set_option maxHeartbeats 4000000

theorem lsb_oneM (M:Structure)(h:AxModel M)(hi:OpenINDModel M):lsbM M (oneM M)=oneM M:=by
  have he:=lsb_oddM M h hi (zeroM M);rwa [mul_zeroM M h] at he

theorem packStep_bit_ltM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(s c i:M.Carrier)(x:Env M n)
    (hp:M.func p (extend (lenM M c) x)=zeroM M∨M.func p (extend (lenM M c) x)=oneM M)
    (hj:ltM M i (lenM M c)):bitM M (packStepM M p s c x) i=bitM M s i:=by
  unfold packStepM
  rcases hp with hp|hp
  · rw [hp,zero_mulM M h hi,add_zeroM M h]
  · rw [hp,ATG.GeoCutPVModelRing1102.one_mulM M h hi,bit_add_pow_belowM M h hi hb _ _ _ hj]

theorem packStep_bit_eqM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(s c:M.Carrier)(x:Env M n)
    (hs:mspM M s (lenM M c)=zeroM M)
    (hp:M.func p (extend (lenM M c) x)=zeroM M∨M.func p (extend (lenM M c) x)=oneM M):
    bitM M (packStepM M p s c x) (lenM M c)=M.func p (extend (lenM M c) x):=by
  unfold packStepM bitM
  rw [bit_model M h]
  rcases hp with hp|hp
  · rw [hp,zero_mulM M h hi,add_zeroM M h,hs,lsb_zeroM M h]
  · rw [hp,ATG.GeoCutPVModelRing1102.one_mulM M h hi,insert_pow_endM M h hi hb _ _ hs,lsb_oneM M h hi]

theorem pack_bit_ltM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(x:Env M n)
    (hp:∀ j,M.func p (extend j x)=zeroM M∨M.func p (extend j x)=oneM M)(i:M.Carrier):∀ c,
    ltM M i (lenM M c)→bitM M (packM M p c x) i=M.func p (extend i x):=by
  let t:Term (n+2):=.app (packedCode p) (Fin.cases (.var 0) (fun j=>.var j.succ.succ))
  let q:Term (n+2):=.app p (fun j=>.var j.succ)
  let f:OpenFormula (n+2):=.imp (.and (.le (.var 1) (len (.var 0))) (.not (.eq (.var 1) (len (.var 0))))) (.eq (bitT t (.var 1)) q)
  apply pind_model M h f (extend i x) (fun c=>ltM M i (lenM M c)→bitM M (packM M p c x) i=M.func p (extend i x))
  · intro c
    change ((M.le i (value M (len (.var 0)) (extend c (extend i x)))∧i≠value M (len (.var 0)) (extend c (extend i x)))→
      value M (bitT t (.var 1)) (extend c (extend i x))=value M q (extend c (extend i x)))↔_
    have ht:value M t (extend c (extend i x))=packM M p c x:=by
      change M.func (packedCode p) _=_;congr 1;funext j;cases j using Fin.cases <;>rfl
    have hq:value M q (extend c (extend i x))=M.func p (extend i x):=rfl
    rw [value_lenM,bitTermM,ht,hq];rfl
  · intro hj;rw [len_zeroM M h] at hj;exact (hj.2 (le_zero_eq M h hi _ hj.1)).elim
  · intro c ih hj
    by_cases hc:c=zeroM M
    · subst c;rw [len_zeroM M h] at hj;exact (hj.2 (le_zero_eq M h hi _ hj.1)).elim
    · let y:=mspM M c (oneM M)
      have hlen:lenM M c=succM M (lenM M y):=len_stepM M h c hc
      rw [hlen] at hj
      have hle:=lt_succ_implies_leM M h hi hb _ _ hj
      rw [pack_stepM M h hi hb p x hp c hc]
      by_cases he:i=lenM M y
      · rw [he];exact packStep_bit_eqM M h hi hb p _ _ x (pack_clearM M h hi hb p x hp y) (hp _)
      · rw [packStep_bit_ltM M h hi hb p _ _ _ x (hp _) ⟨hle,he⟩]
        exact ih ⟨hle,he⟩

theorem pack_bit_geM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(x:Env M n)
    (hp:∀ j,M.func p (extend j x)=zeroM M∨M.func p (extend j x)=oneM M)(c i:M.Carrier)
    (hj:M.le (lenM M c) i):bitM M (packM M p c x) i=zeroM M:=by
  unfold bitM;rw [bit_model M h,msp_after_lenM M h hi hb _ _ (le_transM M h hi hb _ _ hj _ (pack_lengthM M h hi hb p x hp c)),lsb_zeroM M h]

theorem pack_freeze_lengthM (M:Structure)(h:AxModel M)(hi:OpenINDModel M)(hb:OneBlockINDModel M){n:Nat}(p:Code (n+1))(x:Env M n)
    (hp:∀ j,M.func p (extend j x)=zeroM M∨M.func p (extend j x)=oneM M)
    (b:M.Carrier)(hz:∀ j,M.le b j→M.func p (extend j x)=zeroM M):∀ c,M.le (lenM M (packM M p c x)) b:=by
  let t:Term (n+2):=.app (packedCode p) (Fin.cases (.var 0) (fun j=>.var j.succ.succ))
  let f:OpenFormula (n+2):=.le (len t) (.var 1)
  apply pind_model M h f (extend b x) (fun c=>M.le (lenM M (packM M p c x)) b)
  · intro c;change M.le (value M (len t) (extend c (extend b x))) b↔_
    have ht:value M t (extend c (extend b x))=packM M p c x:=by
      change M.func (packedCode p) _=_;congr 1;funext j;cases j using Fin.cases <;>rfl
    rw [value_lenM,ht]
  · rw [pack_zeroM M h,len_zeroM M h];exact zero_leM M h _
  · intro c ih
    by_cases hc:c=zeroM M
    · subst c;rw [pack_zeroM M h,len_zeroM M h];exact zero_leM M h _
    · let y:=mspM M c (oneM M)
      by_cases hby:M.le b (lenM M y)
      · rw [pack_stepM M h hi hb p x hp c hc]
        unfold packStepM
        rw [hz _ hby,zero_mulM M h hi,add_zeroM M h]
        exact ih
      · have hyb:ltM M (lenM M y) b:=⟨(le_totalM M h hi _ _).resolve_right hby,fun he=>hby (he ▸ le_reflM M h hi _)⟩
        have hc':M.le (lenM M c) b:=by rw [len_stepM M h c hc];exact (succ_leM M h _ _).mpr hyb
        exact le_transM M h hi hb _ _ hc' _ (pack_lengthM M h hi hb p x hp c)

#print axioms pack_bit_ltM
#print axioms pack_bit_geM
#print axioms pack_freeze_lengthM
end
end ATG.GeoCutPVModelPackedBit1103
