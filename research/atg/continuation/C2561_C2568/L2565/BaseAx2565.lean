import LengthLaws2565
namespace ATG.PAResearch.L2565
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2557
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "B0" => actualBinary A P

theorem val_z {n:Nat} (x:Fin n→A.α):value B0 z x=A.zero:=rfl
theorem val_succ {n:Nat} (t:Term n) (x:Fin n→A.α):value B0 (succ t) x=A.succ (value B0 t x):=rfl
theorem val_one {n:Nat} (x:Fin n→A.α):value B0 one x=oneA A:=rfl
theorem val_two {n:Nat} (x:Fin n→A.α):value B0 two x=twoA A:=rfl
theorem val_add {n:Nat} (a b:Term n) (x:Fin n→A.α):value B0 (add a b) x=A.add (value B0 a x) (value B0 b x):=rfl
theorem val_mul {n:Nat} (a b:Term n) (x:Fin n→A.α):value B0 (mul a b) x=A.mul (value B0 a x) (value B0 b x):=rfl
theorem val_len {n:Nat} (a:Term n) (x:Fin n→A.α):value B0 (len a) x=(M).length (value B0 a x):=rfl
theorem val_ms {n:Nat} (a b:Term n) (x:Fin n→A.α):value B0 (ms a b) x=mspRun A P (value B0 a x) (value B0 b x):=rfl
theorem val_sh {n:Nat} (a b:Term n) (x:Fin n→A.α):value B0 (sh a b) x=
    powRun A P (twoA A) (A.mul ((M).length (value B0 a x)) ((M).length (value B0 b x))):=rfl
theorem val_var {n:Nat} (j:Fin n) (x:Fin n→A.α):value B0 (.var j) x=x j:=rfl

theorem basic_actual (p:OpenFormula 2) (h:p∈basic12) (env:Fin 2→A.α) :
    Holds B0 env (embedOpen p) := by
  simp only [basic12,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [embedOpen,Holds,iffF,val_z A P,val_succ A P,val_one A P,val_two A P,val_add A P,
    val_mul A P,val_len A P,val_ms A P,val_sh A P,x,y,val_var A P]
  · exact (C0).add0 _
  · exact (C0).addS _ _
  · exact zero_le A C0 _
  · change (leP A (A.succ (env 1)) (env 0)→leP A (env 1) (env 0)∧env 1≠env 0)∧(leP A (env 1) (env 0)∧env 1≠env 0→leP A (A.succ (env 1)) (env 0))
    rw [succ_le_lt A C0]
    exact ⟨(lt_form A P _ _).mpr,(lt_form A P _ _).mp⟩
  · exact len_zero A P
  · intro h
    rw [msp_one A P]
    exact len_half_step A P _ h
  · exact msp_zero A P _
  · exact msp_parity A P _ _
  · exact (C0).mul0 _
  · exact (C0).mulS _ _
  · exact smash_zero_one A P
  · exact smash_step A P _ _

#print axioms basic_actual
end ATG.PAResearch.L2565
