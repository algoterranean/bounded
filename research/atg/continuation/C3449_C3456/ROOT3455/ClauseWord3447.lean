import AppendCells3447
import ReadPayload3428
namespace ATG.PAResearch.ROOT3447
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.A3377 ATG.PAResearch.D3356
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 8000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
-- Actual 15-bit literal negative unit clause: 000 011 100 101 001.
def firstClauseD3447:DFormula:=
 dor (.eq (.var 0) (coeffT3356 4))
 (dor (.eq (.var 0) (coeffT3356 5))
 (dor (.eq (.var 0) (coeffT3356 6))
 (dor (.eq (.var 0) (coeffT3356 9))
 (dor (.eq (.var 0) (coeffT3356 11)) (.eq (.var 0) (coeffT3356 14))))))
include P in
theorem firstClauseExact3447(ρ:A.Env)(i:A.α):
 feval E (Arithmetic.push i ρ) firstClauseD3447↔
 i=num M 4∨i=num M 5∨i=num M 6∨i=num M 9∨i=num M 11∨i=num M 14:=by
 simp only [firstClauseD3447,Arithmetic.dor_eval,Arithmetic.feval,Arithmetic.teval,coeffTExact3356 A P]
 rfl
include P in
theorem firstClauseWord3447:
 ∃B,(M).length B=A.succ (num M 15)∧(M).bit (num M 15) B∧
 ∀i:Nat,i<15→((M).bit (num M i) B↔i=4∨i=5∨i=6∨i=9∨i=11∨i=14):=by
 let ρ:A.Env:=fun _=>A.zero
 obtain ⟨B,hl,hb,hm⟩:=actual_marked_comprehension A P firstClauseD3447 (num M 15) ρ
 refine ⟨B,hl,hm,?_⟩
 intro i hi
 rw [hb (num M i) (numeralLt A P i 15 hi),firstClauseExact3447 A P]
 constructor
 · rintro (h|h|h|h|h|h)
   · exact Or.inl (numInj2981 A P h)
   · exact Or.inr (Or.inl (numInj2981 A P h))
   · exact Or.inr (Or.inr (Or.inl (numInj2981 A P h)))
   · exact Or.inr (Or.inr (Or.inr (Or.inl (numInj2981 A P h))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (numInj2981 A P h)))))
   · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (numInj2981 A P h)))))
 · rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> simp
#print axioms firstClauseExact3447
#print axioms firstClauseWord3447
end ATG.PAResearch.ROOT3447
