import PaperIVSeries1083GateMul
namespace ATG.PaperIVSeries1083.Gate
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATG.PaperIVSeries1082.Word
set_option maxHeartbeats 1500000

theorem eval_opDivMod_value (n : NEnv listModel) (S : SEnv listModel) (k x y q r aux : E) (d : Nat)
    (hq : val (ev n S k d) (S 0) (ev n S q d)<2^(ev n S k d))
    (hy : val (ev n S k d) (S 0) (ev n S y d)<2^(ev n S k d))
    (h : Eval listModel n S (opDivMod k x y q r aux d)) :
    val (ev n S k d) (S 0) (ev n S q d)=
       val (ev n S k d) (S 0) (ev n S x d)/val (ev n S k d) (S 0) (ev n S y d) ∧
    val (ev n S k d) (S 0) (ev n S r d)=
       val (ev n S k d) (S 0) (ev n S x d)%val (ev n S k d) (S 0) (ev n S y d) := by
  change Eval listModel n S (opMul k q y aux (succ aux) d) ∧
    Eval listModel n S (opAdd k aux r x (add aux (succ (succ (add k (twice k))))) d) ∧
    Eval listModel n S (opLess k r y d) at h
  obtain ⟨hm,ha,hl⟩:=h
  have hmul := eval_opMul_value _ _ _ _ _ _ _ _ hq hy hm
  have hadd := eval_opAdd_value _ _ _ _ _ _ _ _ ha
  have hlt := (eval_opLess _ _ _ _ _ _).mp hl
  exact (divmod_exact _ _ _ _ (by omega)).mp ⟨hadd.symm.trans (by rw [hmul]),hlt⟩

#print axioms eval_opDivMod_value
end ATG.PaperIVSeries1083.Gate
