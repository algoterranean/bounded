import GuardedProofRows
import GuardedEffectiveCuts

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def contextCode (G : List FullFormula) : Nat := Encodable.encode (G.map godelFull)
def decodeContext (n : Nat) : List FullFormula :=
  ((Encodable.decode (α:=List Nat) n).getD []).map decodeFull

theorem decodeContext_code (G : List FullFormula) : decodeContext (contextCode G)=G := by
  simp [decodeContext,contextCode,List.map_map,Function.comp_def,decodeFull_godel]

def encodeRule : ProofRule → List Nat
  | .hyp G p => [0,contextCode G,godelFull p]
  | .axiomOf G p => [1,contextCode G,godelFull p]
  | .weakening G D p => [2,contextCode G,contextCode D,godelFull p]
  | .truthI G => [3,contextCode G]
  | .falseE G p => [4,contextCode G,godelFull p]
  | .andI G p q => [5,contextCode G,godelFull p,godelFull q]
  | .andEL G p q => [6,contextCode G,godelFull p,godelFull q]
  | .andER G p q => [7,contextCode G,godelFull p,godelFull q]
  | .orIL G p q => [8,contextCode G,godelFull p,godelFull q]
  | .orIR G p q => [9,contextCode G,godelFull p,godelFull q]
  | .orE G p q r => [10,contextCode G,godelFull p,godelFull q,godelFull r]
  | .impI G p q => [11,contextCode G,godelFull p,godelFull q]
  | .impE G p q => [12,contextCode G,godelFull p,godelFull q]
  | .notI G p => [13,contextCode G,godelFull p]
  | .notE G p => [14,contextCode G,godelFull p]
  | .classicalE G p => [15,contextCode G,godelFull p]
  | .allNI G p => [16,contextCode G,godelFull p]
  | .allNE G p a => [17,contextCode G,godelFull p,godelTerm a]
  | .someNI G p a => [18,contextCode G,godelFull p,godelTerm a]
  | .someNE G p q => [19,contextCode G,godelFull p,godelFull q]
  | .allSI G p => [20,contextCode G,godelFull p]
  | .allSE G p i => [21,contextCode G,godelFull p,i]
  | .someSI G p i => [22,contextCode G,godelFull p,i]
  | .someSE G p q => [23,contextCode G,godelFull p,godelFull q]
  | .eqNI G a => [24,contextCode G,godelTerm a]
  | .eqNE G p a b => [25,contextCode G,godelFull p,godelTerm a,godelTerm b]
  | .eqSI G i => [26,contextCode G,i]
  | .eqSE G p i j => [27,contextCode G,godelFull p,i,j]
  | .boundedUnfold G v => [28,contextCode G,godelBound v]
  | .boundedFold G v => [29,contextCode G,godelBound v]

def decodeRule (xs : List Nat) : ProofRule :=
  match xs.getD 0 0 with
  | 0 => .hyp (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0))
  | 1 => .axiomOf (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0))
  | 2 => .weakening (decodeContext (xs.getD 1 0)) (decodeContext (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 3 => .truthI (decodeContext (xs.getD 1 0))
  | 4 => .falseE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0))
  | 5 => .andI (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 6 => .andEL (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 7 => .andER (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 8 => .orIL (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 9 => .orIR (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 10 => .orE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0)) (decodeFull (xs.getD 4 0))
  | 11 => .impI (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 12 => .impE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 13 => .notI (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0))
  | 14 => .notE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0))
  | 15 => .classicalE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0))
  | 16 => .allNI (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0))
  | 17 => .allNE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeTerm (xs.getD 3 0))
  | 18 => .someNI (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeTerm (xs.getD 3 0))
  | 19 => .someNE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 20 => .allSI (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0))
  | 21 => .allSE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (id (xs.getD 3 0))
  | 22 => .someSI (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (id (xs.getD 3 0))
  | 23 => .someSE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeFull (xs.getD 3 0))
  | 24 => .eqNI (decodeContext (xs.getD 1 0)) (decodeTerm (xs.getD 2 0))
  | 25 => .eqNE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (decodeTerm (xs.getD 3 0)) (decodeTerm (xs.getD 4 0))
  | 26 => .eqSI (decodeContext (xs.getD 1 0)) (id (xs.getD 2 0))
  | 27 => .eqSE (decodeContext (xs.getD 1 0)) (decodeFull (xs.getD 2 0)) (id (xs.getD 3 0)) (id (xs.getD 4 0))
  | 28 => .boundedUnfold (decodeContext (xs.getD 1 0)) (decodeBound (xs.getD 2 0))
  | 29 => .boundedFold (decodeContext (xs.getD 1 0)) (decodeBound (xs.getD 2 0))
  | _ => .truthI []

theorem decodeRule_code (u : ProofRule) : decodeRule (encodeRule u)=u := by
  cases u <;> simp [decodeRule,encodeRule,decodeContext_code,decodeFull_godel,decodeTerm_godel,decodeBound_godel]

def judgmentCode (u : ProofJudgment) : Nat×Nat := (contextCode u.1,godelFull u.2)
theorem contextCode_inj : Function.Injective contextCode := by
  intro a b h
  rw [←decodeContext_code a,←decodeContext_code b,h]

theorem judgmentCode_inj : Function.Injective judgmentCode := by
  intro a b h
  apply Prod.ext
  · exact contextCode_inj (congrArg Prod.fst h)
  · exact godelFull_injective (congrArg Prod.snd h)

theorem codedList_mem {α β : Type} [BEq β] [LawfulBEq β] {f : α→β}
    (hf : Function.Injective f) (j : α) (xs : List α) :
    (xs.map f).contains (f j)=true ↔ j∈xs := by
  rw [List.contains_iff_mem,List.mem_map]
  exact ⟨fun ⟨x,hx,h⟩=>hf h ▸ hx,fun hx=>⟨j,hx,rfl⟩⟩

def proofAxioms (A : List Nat) : Theory := fun p => godelFull p∈A

def conditionCheck (A : List Nat) : ProofRule → Bool
  | .hyp G p => (G.map godelFull).contains (godelFull p)
  | .axiomOf G p => A.contains (godelFull p)
  | .weakening G D p => (G.map godelFull).all (fun q=>(D.map godelFull).contains q)
  | _ => true

theorem conditionCheck_exact (A : List Nat) (u : ProofRule) :
    conditionCheck A u=true ↔ u.condition (proofAxioms A) := by
  cases u <;> simp [conditionCheck,ProofRule.condition,proofAxioms]
  · constructor
    · rintro ⟨a,ha,he⟩
      exact godelFull_injective he ▸ ha
    · intro h
      exact ⟨_,h,rfl⟩
  · constructor
    · intro h z hz
      obtain ⟨a,ha,he⟩:=h z hz
      exact godelFull_injective he ▸ ha
    · intro h z hz
      exact ⟨z,h z hz,rfl⟩

def rowsCheck (A : List Nat) : List ProofRule → Bool
  | [] => true
  | u::us => conditionCheck A u &&
      (u.premises.map judgmentCode).all
        (fun j=>(us.map (judgmentCode ∘ ProofRule.conclusion)).contains j) &&
      rowsCheck A us

theorem rowsCheck_exact (A : List Nat) (us : List ProofRule) :
    rowsCheck A us=true ↔ ProofRowsGood (proofAxioms A) us := by
  induction us with
  | nil=>simp [rowsCheck,ProofRowsGood]
  | cons u us ih=>
    simp only [rowsCheck,Bool.and_eq_true,ih,conditionCheck_exact,ProofRowsGood,List.all_eq_true,List.mem_map]
    constructor
    · rintro ⟨⟨hc,hp⟩,hr⟩
      refine ⟨hc,?_,hr⟩
      intro j hj
      have hh:=hp (judgmentCode j) ⟨j,hj,rfl⟩
      rw [←List.mem_map]
      exact (codedList_mem judgmentCode_inj j (us.map ProofRule.conclusion)).mp
        (by simpa [List.map_map] using hh)
    · rintro ⟨hc,hp,hr⟩
      refine ⟨⟨hc,?_⟩,hr⟩
      rintro k ⟨j,hj,rfl⟩
      have hh:=(codedList_mem judgmentCode_inj j (us.map ProofRule.conclusion)).mpr (List.mem_map.mpr (hp j hj))
      simpa [List.map_map] using hh

/-- An ordinary natural-list input is decoded to raw rules. The output flag
has no semantic test and refers only to the finite supplied axiom codes. -/
def codedProofCheck (A : List Nat) (rs : List (List Nat)) (goal : Nat) : Bool :=
  let us:=rs.map decodeRule
  rowsCheck A us && (us.map (judgmentCode ∘ ProofRule.conclusion)).contains (contextCode [],goal)

theorem codedProofCheck_exact (A : List Nat) (p : FullFormula) :
    Provable (proofAxioms A) p ↔ ∃ rs,codedProofCheck A rs (godelFull p)=true := by
  rw [Provable,proofRows_iff]
  constructor
  · rintro ⟨us,hu,hj⟩
    refine ⟨us.map encodeRule,?_⟩
    have hm : (us.map encodeRule).map decodeRule=us := by
      simp [List.map_map,Function.comp_def,decodeRule_code]
    simp only [codedProofCheck,hm,Bool.and_eq_true,rowsCheck_exact]
    refine ⟨hu,?_⟩
    simpa [List.map_map,judgmentCode] using (codedList_mem judgmentCode_inj ([],p) (us.map ProofRule.conclusion)).mpr hj
  · rintro ⟨rs,hr⟩
    refine ⟨rs.map decodeRule,?_⟩
    simp only [codedProofCheck,Bool.and_eq_true,rowsCheck_exact] at hr
    refine ⟨hr.1,?_⟩
    apply (codedList_mem judgmentCode_inj ([],p) ((rs.map decodeRule).map ProofRule.conclusion)).mp
    simpa [List.map_map,judgmentCode] using hr.2

#print axioms decodeContext_code
#print axioms decodeRule_code
#print axioms judgmentCode_inj
#print axioms conditionCheck_exact
#print axioms rowsCheck_exact
#print axioms codedProofCheck_exact
end
end ATG.GuardedResourcePrograms
