import PaperIISourceLCC
/-! Source list size: compiler output is independent of any evaluated
routine/report. Bound actual state table by the total finite literal
descriptor length, charging the specialized negative description too. -/
namespace ATG.PaperII.SourceCodeBudget
open PaperI PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SourceStageAdequacy
open ATG.PaperII.DynamicStages ATG.PaperII.SourceLCC 
abbrev Bits := PaperI.Native.Bits
abbrev Pair := Nat×Nat

def stages (g h : Nat→Routine) (R : Pair→NegativeFamily) (l : List Pair) (x : Bits) : List Stage :=
  l.map (fun p=>stageOf (g p.1) (h p.2) ((R p).negativeCode x) x)

def sourceCode (g h : Nat→Routine) (R : Pair→NegativeFamily) (l : List Pair) (x : Bits) (default : Bool) : Code :=
  compiled default (stages g h R l x)

theorem source_code_exact (g h : Nat→Routine) (R : Pair→NegativeFamily) (l : List Pair)
    (x F : Bits) (T : Nat) (default : Bool) :
    sourceCode g h R l x default=emitted default (l.map (actualSpec g h R x F T)) := by
  unfold sourceCode emitted stages
  rw [List.map_map]
  rfl

theorem source_code_legal (g h : Nat→Routine) (R : Pair→NegativeFamily) (l : List Pair)
    (x : Bits) (default : Bool) : Legal .decision (sourceCode g h R l x default) := by
  rw [source_code_exact g h R l x [] 0]
  rw [←spec_list_exact g h R l x [] 0]
  exact compiled_legal _ _ (specs_legal _ _ _ _)

def literalBudget (g h : Nat→Routine) (R : Pair→NegativeFamily) (x : Bits) (l : List Pair) : Nat :=
  (l.map (fun p=>(markedCode .search (g p.1).code).length+
      (markedCode .search (h p.2).code).length+
      (markedCode .decision ((R p).negativeCode x)).length)).sum

theorem code_q_le_marked (k : Kind) (C : Code) (h:Legal k C) :
    C.q≤(markedCode k C).length := by
  rw [serialize_length _ _ h]
  omega

theorem state_literal_bound (g h : Nat→Routine) (R : Pair→NegativeFamily) (x : Bits) (l : List Pair) :
    stateBudget (stages g h R l x)≤1+(x.length+DynamicVerifier.Q+39)*literalBudget g h R x l := by
  induction l with
  | nil => simp [stages,stateBudget,literalBudget]
  | cons p l ih =>
    simp only [stages,List.map_cons,stateBudget]
    change (stageOf (g p.1) (h p.2) ((R p).negativeCode x) x).generator.q+
      (stageOf (g p.1) (h p.2) ((R p).negativeCode x) x).positive.q+
      (stageOf (g p.1) (h p.2) ((R p).negativeCode x) x).negative.q+25+
      stateBudget (stages g h R l x)≤_
    rw [show (stageOf (g p.1) (h p.2) ((R p).negativeCode x) x).generator.q+
      (stageOf (g p.1) (h p.2) ((R p).negativeCode x) x).positive.q+
      (stageOf (g p.1) (h p.2) ((R p).negativeCode x) x).negative.q+25=
        (g p.1).code.q*(x.length+2)+(h p.2).code.q*(x.length+2)+DynamicVerifier.Q+
          ((R p).negativeCode x).q+37 from DynamicPositive.stage_states _ _ _ _]
    let a:=(markedCode .search (g p.1).code).length
    let b:=(markedCode .search (h p.2).code).length
    let c:=(markedCode .decision ((R p).negativeCode x)).length
    let M:=x.length+DynamicVerifier.Q+39
    have ha:(g p.1).code.q≤a:=code_q_le_marked _ _ (g p.1).legal
    have hb:(h p.2).code.q≤b:=code_q_le_marked _ _ (h p.2).legal
    have hc:((R p).negativeCode x).q≤c:=code_q_le_marked _ _ ((R p).legal x)
    have hc1:1≤c:=by
      have h:=((R p).legal x).1
      omega
    have hM:x.length+2≤M:=by dsimp [M]; omega
    have h1:=Nat.mul_le_mul ha hM
    have h2:=Nat.mul_le_mul hb hM
    have h3:=Nat.mul_le_mul_left c (show DynamicVerifier.Q+38≤M by dsimp [M]; omega)
    have h4:=Nat.mul_le_mul_left (DynamicVerifier.Q+37) hc1
    simp only [Nat.mul_one] at h4
    change (g p.1).code.q*(x.length+2)≤a*M at h1
    change (h p.2).code.q*(x.length+2)≤b*M at h2
    change c*(DynamicVerifier.Q+38)≤c*M at h3
    rw [show DynamicVerifier.Q+38=1+(DynamicVerifier.Q+37) by omega,Nat.mul_add,Nat.mul_one,Nat.mul_comm c (DynamicVerifier.Q+37)] at h3
    change stateBudget (stages g h R l x)≤1+M*literalBudget g h R x l at ih
    change _≤1+M*((a+b+c)+literalBudget g h R x l)
    simp only [Nat.mul_add] at h1 h2 ⊢
    rw [Nat.mul_comm M a,Nat.mul_comm M b,Nat.mul_comm M c]
    omega

theorem compiled_literal_bound (g h : Nat→Routine) (R : Pair→NegativeFamily) (x : Bits) (l : List Pair)
    (default : Bool) :
    let B:=1+(x.length+DynamicVerifier.Q+39)*literalBudget g h R x l
    (markedCode .decision (sourceCode g h R l x default)).length≤B+2+972*B*(B+24) := by
  intro B
  have hs:(sourceCode g h R l x default).q≤B:=by
    rw [sourceCode,states_exact]
    exact state_literal_bound g h R x l
  have hsize:=marked_size default ((l.map (actualSpec g h R x [] 0))) (by rw [←spec_list_exact]; exact specs_legal _ _ _ _)
  dsimp only at hsize
  rw [←source_code_exact] at hsize
  have hq : stateBudget ((l.map (actualSpec g h R x [] 0)).map Prod.fst) = (sourceCode g h R l x default).q := by
    rw [source_code_exact g h R l x [] 0]
    exact (states_exact default _).symm
  rw [hq] at hsize
  let q:=(sourceCode g h R l x default).q
  have hm:972*q*(q+24)≤972*B*(B+24):=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (by omega)
  change (markedCode .decision (sourceCode g h R l x default)).length≤q+2+972*q*(q+24) at hsize
  change q≤B at hs
  exact Nat.le_trans hsize (Nat.add_le_add (Nat.add_le_add_right hs 2) hm)

#print axioms source_code_exact
#print axioms source_code_legal
#print axioms code_q_le_marked
#print axioms state_literal_bound
#print axioms compiled_literal_bound
end ATG.PaperII.SourceCodeBudget
