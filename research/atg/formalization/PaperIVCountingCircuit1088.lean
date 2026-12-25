import PaperIVCountingClause1088
namespace ATG.PaperIVCounting1088
open ATG.PaperIVCoordinate1077 ATG.PaperIVBalanced1078 ATG.PaperIVBalanced1079
open ATG.PaperIVBalanced1087

def toVar {n k : Nat} (v : Wire n k) : Fin (n+k+1) :=
  ⟨codeWire v,codeWire_bound v⟩

def fromVar {n k : Nat} (i : Fin (n+k+1)) : Wire n k :=
  if h0:i.val=0 then chart
  else if h:i.val≤n then input ⟨i.val-1,by omega⟩
  else wire ⟨i.val-(n+1),by omega⟩

theorem toVar_fromVar {n k : Nat} (i : Fin (n+k+1)) :
    toVar (fromVar i)=i := by
  apply Fin.ext
  unfold fromVar
  split
  · rename_i h
    simpa [toVar,chart,codeWire] using h.symm
  · split
    · rename_i h0 h
      simp [toVar,input,codeWire]
      omega
    · rename_i h0 h
      simp [toVar,wire,codeWire]
      omega

theorem fromVar_toVar {n k : Nat} (v : Wire n k) :
    fromVar (toVar v)=v := by
  cases v with
  | inl v =>
    cases v with
    | none => simp [fromVar,toVar,codeWire,chart]
    | some j =>
      have hj : j.val+1≤n := by omega
      simp [fromVar,toVar,codeWire,hj,input]
  | inr i =>
    have hi : ¬n+1+i.val≤n := by omega
    simp [fromVar,toVar,codeWire,hi,wire]

def row {n k : Nat} (G : Program n k) (i : Fin (n+k)) : GateEquation (Wire n k) :=
  (sourceRows G).get ⟨i.val,by simpa [sourceRows_length] using i.isLt⟩

theorem row_mem {n k : Nat} (G : Program n k) (i : Fin (n+k)) :
    row G i∈sourceRows G := List.get_mem _ _

theorem row_surj {n k : Nat} (G : Program n k) (g : GateEquation (Wire n k))
    (hg : g∈sourceRows G) : ∃ i : Fin (n+k),row G i=g := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hg
  exact ⟨⟨i,by simpa [sourceRows_length] using hi⟩,he⟩

def mapClause {n k : Nat} (C : Clause (Wire n k)) : Clause (Fin (n+k+1)) :=
  fun j => (toVar (C j).1,(C j).2)

/-- Actual 3-CNF with no unallocated variables. Every guard and gate
has eight clauses (including tautological padding), two remaining clauses
pin chart and designated output. Repeated variables are not deduplicated. -/
def circuitCNF {n k : Nat} (G : Program n k) (out : Wire n k) :
    CNF3 (n+k+1) (2+(n+k)*8) :=
  Fin.addCases (fun i : Fin 2 => mapClause (pin (if i=0 then chart else out) true))
    (fun i : Fin ((n+k)*8) => mapClause
      (gateClause (row G ⟨i.val/8,by omega⟩) ⟨i.val%8,by omega⟩))

theorem circuitCNF_gate {n k : Nat} (G : Program n k) (out : Wire n k)
    (i : Fin (n+k)) (j : Fin 8) :
    circuitCNF G out (Fin.natAdd 2 ⟨8*i.val+j.val,by omega⟩)=mapClause (gateClause (row G i) j) := by
  have hdiv : (8*i.val+j.val)/8=i.val := by omega
  have hmod : (8*i.val+j.val)%8=j.val := by omega
  simp only [circuitCNF,Fin.addCases_right]
  have hi : (⟨(8*i.val+j.val)/8,by omega⟩ : Fin (n+k))=i := Fin.ext hdiv
  have hj : (⟨(8*i.val+j.val)%8,by omega⟩ : Fin 8)=j := Fin.ext hmod
  rw [hi,hj]

theorem circuitCNF_pin {n k : Nat} (G : Program n k) (out : Wire n k) :
    circuitCNF G out (Fin.castAdd ((n+k)*8) (0:Fin 2))=mapClause (pin chart true) ∧
    circuitCNF G out (Fin.castAdd ((n+k)*8) (1:Fin 2))=mapClause (pin out true) := by
  simp [circuitCNF]

def readWires {n k : Nat} (x : Fin (n+k+1)→Bool) : Wire n k→Bool := x∘toVar

theorem circuitCNF_exact {n k : Nat} (G : Program n k) (out : Wire n k)
    (x : Fin (n+k+1)→Bool) :
    (∀ i,1≤clauseTally (circuitCNF G out) x i) ↔
      readWires x chart=true ∧ readWires x out=true ∧
        satisfiesRows (readWires x) (sourceRows G) := by
  simp only [cnf_clause_tally]
  constructor
  · intro h
    have hp0 := h (Fin.castAdd ((n+k)*8) (0:Fin 2))
    have hp1 := h (Fin.castAdd ((n+k)*8) (1:Fin 2))
    rw [(circuitCNF_pin G out).1] at hp0
    rw [(circuitCNF_pin G out).2] at hp1
    refine ⟨(pin_sat _ _ _).mp ((mapClause_sat toVar x _).mp hp0),
      (pin_sat _ _ _).mp ((mapClause_sat toVar x _).mp hp1),?_⟩
    intro g hg
    obtain ⟨i,rfl⟩ := row_surj G g hg
    apply (gateClause_exact _ _).mp
    intro j
    have hh := h (Fin.natAdd 2 ⟨8*i.val+j.val,by omega⟩)
    rw [circuitCNF_gate G out i j] at hh
    exact (mapClause_sat toVar x _).mp hh
  · rintro ⟨ht,ho,hg⟩
    intro i
    refine Fin.addCases (motive:=fun i => ClauseSat x (circuitCNF G out i)) ?_ ?_ i
    · intro j
      fin_cases j
      · change ClauseSat x (circuitCNF G out (Fin.castAdd ((n+k)*8) (0:Fin 2)))
        rw [(circuitCNF_pin G out).1]
        exact (mapClause_sat toVar x _).mpr ((pin_sat _ _ _).mpr ht)
      · change ClauseSat x (circuitCNF G out (Fin.castAdd ((n+k)*8) (1:Fin 2)))
        rw [(circuitCNF_pin G out).2]
        exact (mapClause_sat toVar x _).mpr ((pin_sat _ _ _).mpr ho)
    · intro j
      simp only [circuitCNF,Fin.addCases_right]
      apply (mapClause_sat toVar x _).mpr
      exact (gateClause_exact _ _).mpr (hg _ (row_mem G _)) _

#print axioms toVar_fromVar
#print axioms fromVar_toVar
#print axioms row_mem
#print axioms row_surj
#print axioms circuitCNF_gate
#print axioms circuitCNF_pin
#print axioms circuitCNF_exact
end ATG.PaperIVCounting1088
