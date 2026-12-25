import PaperIVCountingCircuit1088
namespace ATG.PaperIVCounting1088
open ATG.PaperIVCoordinate1077 ATG.PaperIVBalanced1078 ATG.PaperIVBalanced1079
open ATG.PaperIVCoordinate1087

def AcceptingInputs {n k : Nat} (G : Program n k) (out : Wire n k) :=
  {a : Fin n→Bool // valuation G true a out=true}

def extend {n k : Nat} (G : Program n k) (a : Fin n→Bool) : Fin (n+k+1)→Bool :=
  valuation G true a ∘ fromVar

def restrict {n k : Nat} (x : Fin (n+k+1)→Bool) : Fin n→Bool :=
  fun j => x (toVar (input j : Wire n k))

theorem read_extend {n k : Nat} (G : Program n k) (a : Fin n→Bool) :
    readWires (extend G a)=valuation G true a := by
  funext v
  simp [readWires,extend,fromVar_toVar]

theorem restrict_extend {n k : Nat} (G : Program n k) (a : Fin n→Bool) :
    restrict (extend G a)=a := by
  funext j
  simp [restrict,extend,fromVar_toVar,valuation,input]

theorem extend_satisfies {n k : Nat} (G : Program n k) (out : Wire n k)
    (a : Fin n→Bool) (ha : valuation G true a out=true) :
    ∀ i,1≤clauseTally (circuitCNF G out) (extend G a) i := by
  rw [circuitCNF_exact,read_extend]
  exact ⟨rfl,ha,valuation_satisfies G true a (fun _ => Or.inl rfl)⟩

theorem satisfying_restrict {n k : Nat} (G : Program n k) (out : Wire n k)
    (x : Fin (n+k+1)→Bool) (hx : ∀ i,1≤clauseTally (circuitCNF G out) x i) :
    valuation G true (restrict x) out=true ∧ x=extend G (restrict x) := by
  obtain ⟨ht,ho,hg⟩ := (circuitCNF_exact G out x).mp hx
  have hv := valuation_unique G (readWires x) hg
  rw [ht] at hv
  have he : readWires x=valuation G true (restrict x) := hv
  refine ⟨by rw [← he]; exact ho,?_⟩
  funext i
  have hi := congrFun he (fromVar i)
  simpa [readWires,extend,toVar_fromVar] using hi

/-- No satisfying input has more than one CNF assignment extending it,
and every accepting input has precisely one. All internal gate values
and the chart bit are forced; no padding variable is introduced. -/
theorem extension_unique {n k : Nat} (G : Program n k) (out : Wire n k)
    (a : Fin n→Bool) :
    valuation G true a out=true ↔
      ∃! x : Fin (n+k+1)→Bool,
        (∀ i,1≤clauseTally (circuitCNF G out) x i) ∧ restrict x=a := by
  constructor
  · intro ha
    refine ⟨extend G a,⟨extend_satisfies G out a ha,restrict_extend G a⟩,?_⟩
    rintro x ⟨hx,hr⟩
    exact (satisfying_restrict G out x hx).2.trans (congrArg (extend G) hr)
  · rintro ⟨x,⟨hx,hr⟩,_⟩
    exact hr ▸ (satisfying_restrict G out x hx).1

def circuitSatEquiv {n k : Nat} (G : Program n k) (out : Wire n k) :
    AcceptingInputs G out ≃ SatAssignments (clauseTally (circuitCNF G out)) where
  toFun a := ⟨extend G a.val,extend_satisfies G out a.val a.property⟩
  invFun x := ⟨restrict x.val,(satisfying_restrict G out x.val x.property).1⟩
  left_inv a := Subtype.ext (restrict_extend G a.val)
  right_inv x := Subtype.ext (satisfying_restrict G out x.val x.property).2.symm

theorem count_exact {n k : Nat} (G : Program n k) (out : Wire n k) :
    Nat.card (AcceptingInputs G out)=
      Nat.card (SatAssignments (clauseTally (circuitCNF G out))) :=
  Nat.card_congr (circuitSatEquiv G out)

def circuitSourceBits {n k : Nat} (G : Program n k) (out : Wire n k) : List Bool :=
  sourceBits (circuitCNF G out)

def circuitQueryBits {n k : Nat} (G : Program n k) (out : Wire n k) : List Bool :=
  reduction (circuitSourceBits G out)

theorem circuitSourceBits_length {n k : Nat} (G : Program n k) (out : Wire n k) :
    (circuitSourceBits G out).length =
      (n+k+1)+(2+(n+k)*8)+2+(2+(n+k)*8)*3*(2*(n+k+1)+1) := by
  exact sourceBits_length _

theorem circuitQueryBits_length {n k : Nat} (G : Program n k) (out : Wire n k) :
    (circuitQueryBits G out).length =
      8*(9*(n+k)+3)^2+16*(9*(n+k)+3)+6 := by
  rw [circuitQueryBits,circuitSourceBits,reduction_roundtrip,cnfBits_length]
  ring

theorem circuitQueryBits_count {n k : Nat} (G : Program n k) (out : Wire n k)
    (d : Nat) (hd : 2≤d) :
    acceptedCount d (circuitQueryBits G out)=Nat.card (AcceptingInputs G out) := by
  rw [circuitQueryBits,reduction_count_all _ d hd,circuitSourceBits,sourceCount,sourceDecode_roundtrip]
  exact (count_exact G out).symm

theorem circuitQueryBits_mod {n k : Nat} (G : Program n k) (out : Wire n k)
    (p d : Nat) (hd : 2≤d) :
    modAccept p d (circuitQueryBits G out)=true ↔ Nat.card (AcceptingInputs G out)%p≠0 := by
  simp [modAccept,circuitQueryBits_count G out d hd]

#print axioms read_extend
#print axioms restrict_extend
#print axioms extend_satisfies
#print axioms satisfying_restrict
#print axioms extension_unique
#print axioms circuitSatEquiv
#print axioms count_exact
#print axioms circuitSourceBits_length
#print axioms circuitQueryBits_length
#print axioms circuitQueryBits_count
#print axioms circuitQueryBits_mod
end ATG.PaperIVCounting1088
