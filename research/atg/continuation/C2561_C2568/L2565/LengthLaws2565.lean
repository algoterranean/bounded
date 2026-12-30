import PowerLaws2565
namespace ATG.PAResearch.L2565
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2557
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "B" => expanded_beta A C0
local notation "I" => expanded_induction A C0
local notation "L" => expanded_length_laws A C0

theorem length_exact (x k:A.α) : LengthRel E Q x k ↔ k=(M).length x :=
  (actualWordGraphs E H B I Q L).len_exact _ _

theorem len_zero : (M).length A.zero=A.zero :=
  ((length_exact A P _ _).mp (Or.inl ⟨rfl,rfl⟩)).symm

theorem len_one : (M).length (oneA A)=oneA A :=
  ((length_exact A P _ _).mp (Or.inr ⟨A.zero,rfl,(div_at_zero A P _ _).mpr rfl⟩)).symm

theorem half_zero_positive (x:A.α) (hx:x≠A.zero) (hh:(Q).half x=A.zero) : x=oneA A := by
  have he:= (intended_div_graph A C0 x (twoA A) (succ_pos A C0 _)).1
  change x=A.add (A.mul (twoA A) ((Q).half x)) ((E).rem x (twoA A)) at he
  rw [hh,(C0).mul0,zero_add A C0] at he
  rcases rem_bool A P x with h|h
  · exact False.elim (hx (he.trans h))
  · exact he.trans h

theorem len_half_step (x:A.α) (hx:x≠A.zero) :
    (M).length x=A.succ ((M).length ((Q).half x)) := by
  by_cases hh:(Q).half x=A.zero
  · rw [hh,len_zero,half_zero_positive A P x hx hh,len_one]
    rfl
  · obtain ⟨i,hi⟩:=highest_internal_exists E H B I Q L ((Q).half x) hh
    have hlen:(M).length ((Q).half x)=A.succ i:=
      ((length_exact A P _ _).mp (Or.inr ⟨i,rfl,hi⟩)).symm
    have hj:divRel E Q x (A.succ i) (oneA A):=(half_shift A P _ _ _).mpr hi
    rw [hlen]
    exact ((length_exact A P _ _).mp (Or.inr ⟨A.succ i,rfl,hj⟩)).symm

theorem smash_zero_one :
    powRun A P (twoA A) (A.mul ((M).length A.zero) ((M).length (oneA A)))=oneA A := by
  rw [len_zero,zero_mul A C0,power_zero]

theorem smash_step (a b:A.α) (ha:a≠A.zero) :
    powRun A P (twoA A) (A.mul ((M).length a) ((M).length (oneA A))) =
      A.mul (twoA A) (powRun A P (twoA A) (A.mul ((M).length (mspRun A P a (oneA A))) ((M).length (oneA A)))) ∧
    powRun A P (twoA A) (A.mul ((M).length b) ((M).length a)) =
      A.mul (powRun A P (twoA A) (A.mul ((M).length b) ((M).length (oneA A))))
        (powRun A P (twoA A) (A.mul ((M).length b) ((M).length (mspRun A P a (oneA A))))) := by
  rw [msp_one,len_one,len_half_step A P a ha]
  change _∧_
  constructor
  · change powRun A P (twoA A) (A.mul (A.succ ((M).length ((Q).half a))) (A.succ A.zero))=_
    simp only [oneA,mul_one A C0,power_succ A P]
  · rw [(C0).mulS,power_add A P]
    change _=A.mul (powRun A P (twoA A) (A.mul ((M).length b) (A.succ A.zero))) _
    rw [mul_one A C0,mul_comm A C0]

#print axioms len_half_step
#print axioms smash_step
end ATG.PAResearch.L2565
