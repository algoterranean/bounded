import NotationFn2557
import BaseGraphs2557
import PaperIIBinarySharpSAT1071
namespace ATG.PAResearch.L2557
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVGrammarBits ATG.BinaryPVBaseAxioms
open ATG.BinaryPVLiteralGrammar PaperI.OrdinaryVerifier
open Arithmetic (feval)
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P

-- Genuine intrinsic formed syntax recursion. Each constructor produces a
-- literal arithmetic graph with certified total unique value in arbitrary PA.
mutual
noncomputable def formedCode : {n:Nat}→Code n→LiteralFn A n
  | _,.zero=>zeroFn A
  | _,.succ=>succFn A
  | _,.add=>addFn A
  | _,.mul=>mulFn A
  | _,.len=>lenFn A P
  | _,.msp=>mspFn A P
  | _,.smash=>smashFn A P
  | _,.compose t=>formedTerm t
  | _,.notation g h0 h1 b=>notationFn A P (formedCode g) (formedCode h0) (formedCode h1) (formedCode b)
noncomputable def formedTerm : {n:Nat}→Term n→LiteralFn A n
  | _,.var i=>variableFn A i
  | _,.app f ts=>composeFn A (formedCode f) (fun i=>formedTerm (ts i))
end

noncomputable def actualBinary : Structure where
  Carrier:=A.α
  func:=fun c=>(formedCode A P c).run
  le:=leP A

theorem formed_term_value : {n:Nat}→(t:Term n)→(x:Fin n→A.α)→
    value (actualBinary A P) t x=(formedTerm A P t).run x
  | _,.var i,x=>rfl
  | _,.app f ts,x=>by
    change (formedCode A P f).run (fun j=>value (actualBinary A P) (ts j) x)=_
    rw [formedTerm]
    change _=(formedCode A P f).run (fun j=>(formedTerm A P (ts j)).run x)
    congr 1;funext j;exact formed_term_value (ts j) x

theorem z_run {n:Nat} (x:Fin n→A.α) :
    (formedTerm A P (z:Term n)).run x=A.zero := by
  rfl

theorem one_run {n:Nat} (x:Fin n→A.α) :
    (formedTerm A P (one:Term n)).run x=oneA A := by
  change A.succ ((formedTerm A P (z:Term n)).run x)=_
  rw [z_run];rfl

theorem cap_zero_one : capRun A A.zero (oneA A)=A.zero := by
  classical
  unfold capRun
  simp

include P in
theorem cap_one_one : capRun A (oneA A) (oneA A)=oneA A := by
  classical
  simp [capRun,ATG.PAResearch.L2525.le_refl A C0 _]

theorem rem_bool (k:A.α) : (E).rem k (twoA A)=A.zero∨(E).rem k (twoA A)=oneA A := by
  have h:= (intended_div_graph A C0 k (twoA A) (succ_pos A C0 _)).2
  change ltP A ((E).rem k (twoA A)) (A.succ (oneA A)) at h
  rcases (lt_succ_cases A C0 _ _).mp h with h|h
  · left
    change ltP A ((E).rem k (twoA A)) (A.succ A.zero) at h
    rcases (lt_succ_cases A C0 _ _).mp h with hf|he
    · exact False.elim (not_lt_zero A C0 _ hf)
    · exact he
  · exact Or.inr h

theorem lsb_actual (k:A.α) :
    (formedCode A P lsbCode).run (fun _=>k)=(E).rem k (twoA A) := by
  classical
  let g:=formedCode A P (.zero:Code 0)
  let h0:=formedCode A P (.compose (z:Term 2))
  let h1:=formedCode A P (.compose (one:Term 2))
  let b:=formedCode A P (.compose (one:Term 1))
  have hg (x:Fin 0→A.α):g.run x=A.zero:=rfl
  have hz (x:Fin 2→A.α):h0.run x=A.zero:=z_run A P x
  have ho (x:Fin 2→A.α):h1.run x=oneA A:=one_run A P x
  have hb (x:Fin 1→A.α):b.run x=oneA A:=one_run A P x
  change recRun A P g h0 h1 b (fun _=>k) k=_
  by_cases hk:k=A.zero
  · subst k
    rw [recRun_zero,hg,hb,cap_zero_one,rem_zero_two A P]
  · rw [recRun_step A P _ _ _ _ _ _ hk,hb]
    rcases rem_bool A P k with h|h
    · rw [if_pos h,hz,cap_zero_one,h]
    · have hn:(E).rem k (twoA A)≠A.zero:=fun he=>(C0).noZero A.zero (h.symm.trans he)
      rw [if_neg hn,ho,cap_one_one A P,h]

theorem bit_actual (z i:A.α) :
    (formedCode A P bitCode).run ![z,i]=oneA A ↔ (M).bit i z := by
  change (formedCode A P lsbCode).run (fun _=>mspRun A P z i)=oneA A ↔ BitRel E Q z i
  rw [lsb_actual]
  unfold BitRel
  constructor
  · intro h
    exact ⟨mspRun A P z i,(mspRun_graph A P _ _ _).mpr rfl,h⟩
  · rintro ⟨y,hy,hrem⟩
    rw [←(mspRun_graph A P _ _ _).mp hy]
    exact hrem

theorem length_onto : Function.Surjective (M).length := by
  intro k
  rcases zero_or_succ A C0 k with rfl|⟨i,rfl⟩
  · refine ⟨A.zero,?_⟩
    exact ((actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q
      (expanded_length_laws A C0)).len_exact _ _ |>.mp (Or.inl ⟨rfl,rfl⟩)).symm
  · obtain ⟨z,hl,_,_⟩:=actual_marked_comprehension A P (.eq .zero .zero) i (fun _=>A.zero)
    exact ⟨z,hl⟩

noncomputable def actualBridge : Bridge (actualBinary A P) M where
  num:=(M).length
  str:=id
  mag:=id
  num_onto:=length_onto A P
  str_onto:=fun a=>⟨a,rfl⟩
  str_inj:=fun _ _ h=>h
  mag_inj:=fun _ _ h=>h
  zero_eq:=rfl
  one_eq:=rfl
  len_num:=fun _=>rfl
  len_str:=fun _=>rfl
  add_eq:=fun _ _=>rfl
  mul_eq:=fun _ _=>rfl
  le_eq:=fun _ _=>Iff.rfl
  bit_eq:=fun a b=>bit_actual A P b a

theorem actual_binary_named_PA (ρ:A.Env) :
    feval A ρ PA_TDec ↔ Holds (actualBinary A P) Fin.elim0 ATG.PaperII.BinarySharpSAT1071.BinaryTDec := by
  rw [actual_named_PA_model A P]
  unfold ATG.PaperII.BinarySharpSAT1071.BinaryTDec closed
  have h:=compile_exact (actualBridge A P) OrdinaryTDecFormula Fin.elim0 (fun _=>z) (fun _=>z)
  have hlen:(M).length A.zero=A.zero:=by
    exact ((actualWordGraphs E H (expanded_beta A C0) (expanded_induction A C0) Q
      (expanded_length_laws A C0)).len_exact _ _ |>.mp (Or.inl ⟨rfl,rfl⟩)).symm
  have hn:nEnv (actualBridge A P) Fin.elim0 (fun _=>z)=(fun _=>A.zero) := by
    funext j
    change (M).length (value (actualBinary A P) z Fin.elim0)=_
    rw [formed_term_value,z_run,hlen]
  have hs:sEnv (actualBridge A P) Fin.elim0 (fun _=>z)=(fun _=>A.zero) := by
    funext j
    change value (actualBinary A P) z Fin.elim0=_
    rw [formed_term_value,z_run]
  rw [hn,hs] at h
  exact h.symm

#print axioms formedCode
#print axioms bit_actual
#print axioms actualBridge
#print axioms actual_binary_named_PA
end ATG.PAResearch.L2557
