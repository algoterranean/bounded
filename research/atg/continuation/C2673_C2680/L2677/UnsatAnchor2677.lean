import NativeConsequences2653
namespace ATG.PAResearch.L2605
open ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589
theorem std_le (x y:Nat):leP StandardNat x y↔x≤y:=by
  change (∃d:Nat,x+d=y)↔x≤y
  constructor
  · rintro ⟨d,rfl⟩;omega
  · intro h;exact ⟨y-x,by omega⟩
end ATG.PAResearch.L2605

-- EXACT HISTORICAL SOURCE NativeExec2605.lean
namespace ATG.PAResearch.L2605
open ATG.TwoSorted

def lenNat (z:Nat):Nat := if z=0 then 0 else z.log2+1

def bitNat (z i:Nat):Bool := decide ((z/(2^i))%2=1)

def numEval (n s:Nat→Nat):NTerm→Nat
  | .var i=>n i
  | .zero=>0
  | .one=>1
  | .add a b=>numEval n s a+numEval n s b
  | .mul a b=>numEval n s a*numEval n s b
  | .length i=>lenNat (s i)

def formEval (n s:Nat→Nat):Formula→Bool
  | .falsum=>false
  | .truth=>true
  | .eq a b=>decide (numEval n s a=numEval n s b)
  | .strEq a b=>decide (s a=s b)
  | .le a b=>decide (numEval n s a≤numEval n s b)
  | .bit a j=>bitNat (s j) (numEval n s a)
  | .not p=> !(formEval n s p)
  | .and p q=>formEval n s p && formEval n s q
  | .or p q=>formEval n s p || formEval n s q
  | .implies p q=> !(formEval n s p) || formEval n s q
  | .allLE t p=>(List.range (numEval n s t+1)).all (fun i=>formEval (push i n) s p)
  | .someLE t p=>(List.range (numEval n s t+1)).any (fun i=>formEval (push i n) s p)


end ATG.PAResearch.L2605

-- EXACT HISTORICAL SOURCE StandardWords2605.lean
namespace ATG.PAResearch.L2605
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2581 ATG.PAResearch.L2589
open Arithmetic (feval)
local notation "S" => StandardNat
local notation "P" => StandardNat_PA
local notation "C0" => core_of_literal_PA S P
local notation "E" => expanded S C0
local notation "H" => expanded_base S C0
local notation "Q" => expanded_half S C0
local notation "G" => actualWordGraphs E H (expanded_beta S C0) (expanded_induction S C0) Q (expanded_length_laws S C0)
local notation "M" => actual_PA_words S P

theorem half_std (z:Nat):(Q).half z=z/2 := by
  apply Eq.symm
  apply ((Q).graph z (z/2)).mp
  change leP S (2*(z/2)) z∧ltP S z (2*(z/2)+2)
  rw [std_le,std_lt]
  constructor
  · omega
  · omega

theorem rem_std (z b:Nat) (hb:0<b):(E).rem z b=z%b := by
  apply Eq.symm
  apply ((H).remainder z b (z%b) ((std_lt 0 b).mpr hb)).mp
  change (∃q:Nat,z=b*q+z%b)∧ltP S (z%b) b
  refine ⟨⟨z/b,?_⟩,(std_lt _ _).mpr (Nat.mod_lt _ hb)⟩
  exact (Nat.div_add_mod z b).symm

theorem div_std (z i y:Nat):
    divRel E Q z i y↔y=z/(2^i) := by
  induction i generalizing y with
  | zero=>
    rw [show (2:Nat)^0=1 from rfl,Nat.div_one]
    exact div_at_zero S P z y
  | succ i ih=>
    rw [show (2:Nat)^(i+1)=2^i*2 from Nat.pow_succ _ _,←Nat.div_div_eq_div_mul]
    constructor
    · intro h
      obtain ⟨x,hx,hy⟩:=(div_at_succ S P z i y).mp h
      rw [hy,half_std,(ih x).mp hx]
    · intro h
      exact (div_at_succ S P z i y).mpr ⟨z/(2^i),(ih _).mpr rfl,by rw [half_std];exact h⟩

theorem power_std (b k y:Nat):PowGraph S P b k y↔y=b^k := by
  induction k generalizing y with
  | zero=>
    constructor
    · intro h;exact power_zero_graph S P _ _ h
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique S P b (0:Nat)
      have hu':u=(1:Nat):=power_zero_graph S P _ _ hu
      rw [hu'] at hu
      rw [h];exact hu
  | succ k ih=>
    constructor
    · intro h
      obtain ⟨u,hu,hy⟩:=power_next_graph S P b k y h
      rw [hy,(ih u).mp hu]
      change b*b^k=b^(k+1)
      rw [Nat.pow_succ,Nat.mul_comm]
    · intro h
      obtain ⟨u,hu,_⟩:=pow_graph_total_unique S P b (k+1)
      obtain ⟨v,hv,heu⟩:=power_next_graph S P b k u hu
      rw [(ih v).mp hv] at heu
      have he:u=y:=by
        change u=b*b^k at heu
        rw [heu,h,Nat.pow_succ,Nat.mul_comm]
      exact he▸hu

theorem nat_length_rel (z:Nat):LengthRel E Q z (lenNat z) := by
  unfold lenNat
  by_cases hz:z=0
  · rw [if_pos hz];exact Or.inl ⟨hz,rfl⟩
  · rw [if_neg hz]
    refine Or.inr ⟨z.log2,rfl,(div_std z _ _).mpr ?_⟩
    change 1=z/(2^z.log2)
    apply Eq.symm
    apply Nat.div_eq_of_lt_le
    · simpa using Nat.log2_self_le hz
    · have h:=Nat.lt_log2_self (n:=z)
      rw [Nat.pow_succ] at h
      omega

theorem length_std (z:Nat):(M).length z=lenNat z:=by
  have h:=(G).len_exact z (lenNat z)
  exact ((h).mp (nat_length_rel z)).symm

theorem bit_std (z i:Nat):(M).bit i z↔bitNat z i=true:=by
  change BitRel E Q z i↔_
  unfold BitRel bitNat
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨y,hy,hm⟩
    rw [(div_std z i y).mp hy,rem_std _ _ (by decide)] at hm
    exact hm
  · intro h
    refine ⟨z/(2^i),(div_std z i _).mpr rfl,?_⟩
    rw [rem_std _ _ (by decide)];exact h

#print axioms half_std
#print axioms rem_std
#print axioms div_std
#print axioms power_std
#print axioms length_std
#print axioms bit_std
end ATG.PAResearch.L2605

-- EXACT HISTORICAL SOURCE NativeEval2605.lean
namespace ATG.PAResearch.L2605
open ATG.TwoSorted
open ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589
local notation "S" => StandardNat
local notation "P" => StandardNat_PA
local notation "M" => actual_PA_words S P
set_option maxHeartbeats 1200000

theorem term_eval (n s:Nat→Nat) (t:NTerm):evalTerm M n s t=numEval n s t:=by
  induction t with
  | var i=>rfl
  | zero=>rfl
  | one=>rfl
  | add a b ha hb=>change Nat.add (evalTerm M n s a) (evalTerm M n s b)=_;rw [ha,hb];rfl
  | mul a b ha hb=>change Nat.mul (evalTerm M n s a) (evalTerm M n s b)=_;rw [ha,hb];rfl
  | length i=>exact length_std (s i)

theorem form_eval (n s:Nat→Nat) (p:Formula):formEval n s p=true↔Eval M n s p:=by
  induction p generalizing n with
  | falsum=>simp [formEval,Eval]
  | truth=>simp [formEval,Eval]
  | eq a b=>change (decide (numEval n s a=numEval n s b)=true)↔evalTerm M n s a=evalTerm M n s b
            rw [term_eval,term_eval,decide_eq_true_eq]
  | strEq a b=>
    change (decide (s a=s b)=true)↔s a=s b
    simp
  | le a b=>change (decide (numEval n s a≤numEval n s b)=true)↔leP S (evalTerm M n s a) (evalTerm M n s b)
            rw [term_eval,term_eval,std_le,decide_eq_true_eq]
  | bit a j=>change bitNat (s j) (numEval n s a)=true↔(M).bit (evalTerm M n s a) (s j)
             rw [term_eval];exact (bit_std _ _).symm
  | not p ih=>
    change ((!formEval n s p)=true)↔¬Eval M n s p
    exact (show ((!formEval n s p)=true)↔¬(formEval n s p=true) from by cases formEval n s p <;> simp).trans (not_congr (ih n))
  | and p q ih jh=>change (formEval n s p && formEval n s q)=true↔Eval M n s p∧Eval M n s q
                   rw [Bool.and_eq_true];exact and_congr (ih n) (jh n)
  | or p q ih jh=>change (formEval n s p || formEval n s q)=true↔Eval M n s p∨Eval M n s q
                  rw [Bool.or_eq_true];exact or_congr (ih n) (jh n)
  | implies p q ih jh=>
    change ((!formEval n s p || formEval n s q)=true)↔(Eval M n s p→Eval M n s q)
    rw [Bool.or_eq_true]
    have hn:((!formEval n s p)=true)↔¬(formEval n s p=true):=by cases formEval n s p <;> simp
    exact (or_congr (hn.trans (not_congr (ih n))) (jh n)).trans (by
      classical
      tauto)
  | allLE t p ih=>
    change (List.all (List.range (numEval n s t+1)) (fun i=>formEval (push i n) s p)=true)↔
      ∀x:Nat,leP S x (evalTerm M n s t)→Eval M (push x n) s p
    rw [term_eval,List.all_eq_true]
    constructor
    · intro h x hx
      exact (ih (push x n)).mp (h x (List.mem_range.mpr (Nat.lt_succ_of_le ((std_le _ _).mp hx))))
    · intro h x hx
      exact (ih (push x n)).mpr (h x ((std_le _ _).mpr (Nat.le_of_lt_succ (List.mem_range.mp hx))))
  | someLE t p ih=>
    change (List.any (List.range (numEval n s t+1)) (fun i=>formEval (push i n) s p)=true)↔
      ∃x:Nat,leP S x (evalTerm M n s t)∧Eval M (push x n) s p
    rw [term_eval,List.any_eq_true]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,(std_le _ _).mpr (Nat.le_of_lt_succ (List.mem_range.mp hx)),(ih (push x n)).mp h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,List.mem_range.mpr (Nat.lt_succ_of_le ((std_le _ _).mp hx)),(ih (push x n)).mpr h⟩

#print axioms term_eval
#print axioms form_eval
end ATG.PAResearch.L2605

namespace ATG.PAResearch.L2605
open ATG.TwoSorted PaperI.OrdinaryVerifier
def rawBool (z w:Nat):Bool :=
  formEval (fun _=>0) (fun i=>if i=0 then z else w) ordinaryRawVerifierFormula

def satBool (z:Nat):Bool :=
  (List.range (2^(lenNat z+2))).any (fun w=>rawBool z w)


end ATG.PAResearch.L2605

namespace ATG.PAResearch.L2605
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589
open ATG.TwoSorted PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.ActualDecisionSyntax
local notation "S"=>StandardNat
local notation "P"=>StandardNat_PA
local notation "M"=>actual_PA_words S P
theorem raw_bool_exact (z w:Nat):rawBool z w=true↔Check S P rawCheckD (rawEnv S z w):=by
  rw [rawCheck_exact]
  exact form_eval _ _ _


theorem sat_bool_exact (z:Nat):satBool z=true↔NumericSat S P z := by
  rw [numeric_sat_finite S P]
  unfold satBool
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,hw,hb⟩
    refine ⟨(2^(lenNat z+2):Nat),?_,w,(std_lt _ _).mpr (List.mem_range.mp hw),(raw_bool_exact _ _).mp hb⟩
    apply (power_std _ _ _).mpr
    rw [length_std];rfl
  · rintro ⟨y,hy,w,hw,hb⟩
    have he: y=(2^(lenNat z+2):Nat):=by
      have h: y=(2^((show Nat from (M).length z)+2):Nat):=(power_std _ _ _).mp hy
      rw [length_std] at h;exact h
    exact ⟨w,List.mem_range.mpr (he▸((std_lt _ _).mp hw)),(raw_bool_exact _ _).mpr hb⟩


#print axioms raw_bool_exact
#print axioms sat_bool_exact
end ATG.PAResearch.L2605

namespace ATG.PAResearch.L2669
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2605 ATG.PAResearch.L2621 ATG.PAResearch.L2653
open Arithmetic (feval push)
open ATG.PaperII
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The valid physical raw CNF consisting of a single empty clause:
-- open, close, marker. Its little-endian marked number is 96.
def emptyClause : CNF := [[]]
def emptyClauseWord : ATG.PaperII.Word := encodeCNF emptyClause
def emptyClauseCode : Nat := 96

theorem emptyClause_valid : RawParser.parse emptyClauseWord=some emptyClause := by decide

theorem emptyClause_code_exact : ATG.BinaryPVCut.decodeBits emptyClauseWord=emptyClauseCode := by decide

-- Exact executable historical old-language arithmetic verifier, not a
-- toy Boolean SAT checker. Finite range bound comes from numeric_sat_finite.
theorem emptyClause_standard_unsat : ¬NumericSat StandardNat StandardNat_PA emptyClauseCode := by
  intro hs
  have hb: satBool emptyClauseCode=true:=(sat_bool_exact _).mpr hs
  have hn:satBool emptyClauseCode=false:=by decide
  rw [hn] at hb
  contradiction

-- Literal actual SAT false verdict has an existential/bounded certificate.
def noSatD : DFormula :=
  substF (fun i=>if i=0 then .zero else .var 0) satScanD

def noSatSigma : ATG.PAResearch.L2621.Sigma noSatD :=
  sigma_subst _ sigma_satScan

theorem noSat_exact (A:Arithmetic.{0}) (P:ModelsPA A) (z:A.α):
    feval A (fun _=>z) noSatD↔¬NumericSat A P z:=by
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  rw [←feval_expanded A C]
  unfold noSatD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E (fun _=>z) (fun i=>if i=0 then .zero else .var 0)=
      push A.zero (fun _=>z):=by
    funext i;cases i <;> rfl
  rw [he]
  change feval (expanded A (core_of_literal_PA A P)) (push A.zero (fun _=>z)) satScanD ↔ _
  rw [satScanD_eval A P z A.zero]
  change BoolRel A A.zero (NumericSat A P z)↔¬NumericSat A P z
  constructor
  · rintro (⟨_,h⟩|⟨h,_⟩)
    · exact False.elim (C.noZero A.zero h.symm)
    · exact h
  · intro h;exact Or.inr ⟨h,rfl⟩

-- Actual all-model PA unsatisfiable input, transferred by checked
-- Sigma1 standard-numeral upward preservation, no SAT hypothesis.
theorem emptyClause_unsat_all_PA (A:Arithmetic.{0}) (P:ModelsPA A):
    ¬NumericSat A P (standardEmbed A emptyClauseCode):=by
  have hs:feval StandardNat (fun _=>emptyClauseCode) noSatD:=
    (noSat_exact StandardNat StandardNat_PA _).mpr emptyClause_standard_unsat
  have h:=sigma_standard_upward A P noSatSigma (fun _=>emptyClauseCode) hs
  exact (noSat_exact A P _).mp h

-- A consistency trap is a literal arithmetic predicate on input that
-- becomes true when a given literal contradiction-proof predicate has
-- a witness. No specific actual PA arithmetization is assumed checked
-- by this generic theorem: Q is its proposed literal consistency guard.
-- If the trap preserves ordinary SAT in every PA model, the proposed
-- consistency sentence must already hold in every PA model.
def trapPositive (Q:DFormula) (A:Arithmetic.{0}) (P:ModelsPA A) (z:A.α):Prop :=
  NumericSat A P z ∨ ¬feval A (fun _=>A.zero) Q

theorem trap_equivalence_forces_guard (Q:DFormula)
    (h:∀(A:Arithmetic.{0}) (P:ModelsPA A),∀z:A.α,
      trapPositive Q A P z→NumericSat A P z):
    ∀A:Arithmetic.{0},ModelsPA A→feval A (fun _=>A.zero) Q:=by
  classical
  intro A P
  by_contra hn
  exact emptyClause_unsat_all_PA A P
    (h A P (standardEmbed A emptyClauseCode) (Or.inr hn))

-- More general one-anchor transfer suffices for the obstruction.
theorem trap_anchor_transport_forces_guard (Q:DFormula)
    (h:∀(M:Arithmetic.{0}) (PM:ModelsPA M),
      ¬feval M (fun _=>M.zero) Q→NumericSat M PM (standardEmbed M emptyClauseCode)):
    ∀M:Arithmetic.{0},ModelsPA M→feval M (fun _=>M.zero) Q:=by
  classical
  intro M PM
  by_contra hn
  exact emptyClause_unsat_all_PA M PM (h M PM hn)

-- Any syntactic trap compiler T producing actual native SAT instances
-- from a contradiction proof, even only at this fixed unsatisfiable
-- anchor, cannot also admit an all-model backward SAT projection unless
-- the chosen consistency guard already holds in all PA models.
theorem trap_compiler_backward_projection_forces_guard (Q:DFormula)
    (T:∀A:Arithmetic.{0},ModelsPA A→A.α→A.α)
    (htrap:∀(A:Arithmetic.{0}) (P:ModelsPA A),
      ¬feval A (fun _=>A.zero) Q→
        NumericSat A P (T A P (standardEmbed A emptyClauseCode)))
    (hback:∀(A:Arithmetic.{0}) (P:ModelsPA A),
      NumericSat A P (T A P (standardEmbed A emptyClauseCode))→
        NumericSat A P (standardEmbed A emptyClauseCode)):
    ∀A:Arithmetic.{0},ModelsPA A→feval A (fun _=>A.zero) Q :=
  trap_anchor_transport_forces_guard Q (fun A P hn=>hback A P (htrap A P hn))

#print axioms emptyClause_valid
#print axioms emptyClause_code_exact
#print axioms emptyClause_standard_unsat
#print axioms noSatSigma
#print axioms noSat_exact
#print axioms emptyClause_unsat_all_PA
#print axioms trap_equivalence_forces_guard
#print axioms trap_anchor_transport_forces_guard
#print axioms trap_compiler_backward_projection_forces_guard
end ATG.PAResearch.L2669
