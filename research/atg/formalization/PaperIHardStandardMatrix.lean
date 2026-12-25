import PaperIHardStandardWitness

namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open PaperI.PrefixVerifier PaperI.OrdinaryVerifier PaperI.OrdinaryPointwise PaperI.VirtualWordSyntax
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem standard_verifyingPair (q b T l : Nat) (E Z O f w : Bits)
    (hv:verify (mark f) (mark w)=true) :
    Eval listModel (lowerNums listModel q b f.length T l w.length)
      (lowerStrs listModel E Z (mark f) O (pairEncode f w) (mark w)) verifyingPair := by
  refine ⟨pairRecord_standard q b T l E Z O f w,?_⟩
  rw [eval_subBound]
  have hn : subNEnv listModel (lowerNums listModel q b f.length T l w.length)
    (lowerStrs listModel E Z (mark f) O (pairEncode f w) (mark w)) (fun _=>.zero)=fun _=>listModel.zero := rfl
  have hs : subSEnv listModel (lowerStrs listModel E Z (mark f) O (pairEncode f w) (mark w))
    (fun i=>if i=0 then 2 else 5)=rawInputs listModel (mark f) (mark w) := by
    funext i;by_cases hi:i=0 <;> simp [subSEnv,lowerStrs,rawInputs,hi]
  rw [hn,hs]
  exact (ordinary_pointwise_marked f w).mpr hv

theorem standard_output_record (q b T : Nat) (E Z f w o : Bits)
    (hl : o.length≤T) (hb:bitAt Z (finalOutLength q b f.length T o.length))
    (hout:∀ i<o.length,Z.getD (finalOutBit q b f.length T i) false=o.getD i false) :
    Eval listModel (lowerNums listModel q b f.length T o.length w.length)
      (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w)) outputRecord := by
  apply (outputRecord_eval _ _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨hl,hb,by simp [mark],(marked_bit_view o _).mpr (Or.inl rfl),?_⟩
  intro i hi
  unfold bitAt
  rw [mark_getD_data hi,hout i hi]

theorem standard_output_success (q b T : Nat) (E Z f w o : Bits) :
    Eval listModel (lowerNums listModel q b f.length T o.length w.length)
      (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w)) outputSuccessful ↔
    bitAt Z (rowBaseN .search q b f.length T T+q)∧verify (mark f) (mark o)=true := by
  unfold outputSuccessful
  simp only [Eval,eval_subBound]
  have hn : subNEnv listModel (lowerNums listModel q b f.length T o.length w.length)
    (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w)) (fun _=>.zero)=fun _=>listModel.zero := rfl
  have hs : subSEnv listModel (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w))
    (fun i=>if i=0 then 2 else 3)=rawInputs listModel (mark f) (mark o) := by
    funext i;by_cases hi:i=0 <;> simp [subSEnv,lowerStrs,rawInputs,hi]
  rw [hn,hs,ordinary_pointwise_marked]
  rfl

theorem standard_matrix_with_trace (tr : Formula) (d q b : Nat) (E Z f w o : Bits)
    (hv:verify (mark f) (mark w)=true)
    (ht:Eval listModel (dynamicEnv q b f.length ((f.length+2)^d)) (traceStrings E Z (mark f)) tr)
    (hl:o.length≤(f.length+2)^d)
    (hb:bitAt Z (finalOutLength q b f.length ((f.length+2)^d) o.length))
    (hout:∀ i<o.length,Z.getD (finalOutBit q b f.length ((f.length+2)^d) i) false=o.getD i false)
    (hf:¬(bitAt Z (rowBaseN .search q b f.length ((f.length+2)^d) ((f.length+2)^d)+q)∧verify (mark f) (mark o)=true)) :
    Eval listModel (lowerNums listModel q b f.length ((f.length+2)^d) o.length w.length)
      (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w))
      (.and ((eq dynT (clockE d dynN)) 0)
        (.and verifyingPair (.and (subBound (fun i=>.var (min i 3)) (fun i=>min i 2) tr)
          (.and outputRecord (.not outputSuccessful))))) := by
  let T:=(f.length+2)^d
  refine ⟨?_,standard_verifyingPair q b T o.length E Z (mark o) f w hv,?_,standard_output_record q b T E Z f w o hl hb hout,?_⟩
  · change T=evalTerm listModel (lowerNums listModel q b f.length T o.length w.length)
      (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w)) (clockE d dynN 0)
    rw [clockE_eval];rfl
  · rw [eval_subBound]
    have hn : subNEnv listModel (lowerNums listModel q b f.length T o.length w.length)
      (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w)) (fun i=>.var (min i 3))=dynamicEnv q b f.length T := by
      funext i
      by_cases hi:i<3
      · interval_cases i <;> rfl
      · simp [subNEnv,evalTerm,Nat.min_eq_right (by omega : (3:Nat) ≤ i),lowerNums,dynamicEnv,
          show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]
    have hs : subSEnv listModel (lowerStrs listModel E Z (mark f) (mark o) (pairEncode f w) (mark w))
      (fun i=>min i 2)=traceStrings E Z (mark f) := by
      funext i
      by_cases hi:i<2
      · interval_cases i <;> rfl
      · simp [subSEnv,lowerStrs,traceStrings,Nat.min_eq_right (by omega : (2:Nat) ≤ i),show i≠0 by omega,show i≠1 by omega]
    rwa [hn,hs]
  · exact fun h=>hf ((standard_output_success q b T E Z f w o).mp h)

#print axioms standard_verifyingPair
#print axioms standard_output_record
#print axioms standard_output_success
#print axioms standard_matrix_with_trace
end
end PaperI.HardNative
