import NativeFirst3197
namespace ATG.PAResearch.L3205
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "n3" => num M 3

-- Actual PA pays stroke and power graphs, and the common horizon
-- for all internally many assignments; no external standard degree.
include P in
theorem windowInputs3205(F N:A.α):
    ∃u v p r T,SumHist3093 A P strokeCountD3093 (fun _=>F) N u v∧
      PowGraph A P (twoA A) (A.mul n3 N) p∧PowGraph A P (twoA A) (A.succ (A.mul n3 N)) r∧r=A.add p p∧
      leP A (A.mul n3 N) T∧leP A (oneA A) T∧
      leP A (A.add (parserStart3085 A (A.mul n3 N)) (A.mul (trialBudget3157 A P N u v) p)) T:=by
  let n:=A.mul n3 N
  obtain ⟨u,v,hc⟩:=strokePrefixExists3093 A P F N
  obtain ⟨r,hr,_⟩:=pow_graph_total_unique A P (twoA A) (A.succ n)
  obtain ⟨p,hp,he⟩:=power_next_graph A P (twoA A) n r hr
  rw [two_mul A C] at he
  let T:=A.add (parserStart3085 A n) (A.mul (trialBudget3157 A P N u v) p)
  have hi:leP A (A.succ (A.succ n)) T:=by
    unfold T parserStart3085
    exact le_trans A C _ _ _ (add_ge_left A _ _) (le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _))
  have hn:leP A n T:=le_trans A C _ _ _ (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))) hi
  have h1:leP A (oneA A) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr (succ_pos A C _)) hi
  exact ⟨u,v,p,r,T,hc,hp,hr,he,hn,h1,le_refl A C _⟩
#print axioms windowInputs3205
end ATG.PAResearch.L3205
