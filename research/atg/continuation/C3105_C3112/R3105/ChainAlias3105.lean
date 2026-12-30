import FunctionalAlias3103
namespace ChainAlias3105
open ATG.PaperII Root3103

abbrev Table := Bool → Bool → Bool
def addGate (F : CNF) (t : Table) : CNF :=
  F ++ gates 0 (formulaWidth F-1) (formulaWidth F) t
def addChain : CNF → List Table → CNF
  | F, [] => F
  | F, t::ts => addChain (addGate F t) ts

theorem gate_width (F : CNF) (h : 2 ≤ formulaWidth F) (t : Table) :
    formulaWidth (addGate F t) = formulaWidth F+1 := by
  apply extension_width F _ 0 (formulaWidth F-1) (by omega) (by omega) t
  intro c
  simp [addGate]

theorem chain_width (F : CNF) (h : 2 ≤ formulaWidth F) (ts : List Table) :
    formulaWidth (addChain F ts) = formulaWidth F + ts.length := by
  induction ts generalizing F with
  | nil => simp [addChain]
  | cons t ts ih =>
    have hw := gate_width F h t
    have h' : 2 ≤ formulaWidth (addGate F t) := by omega
    simp only [addChain,List.length_cons]
    rw [ih _ h',hw]
    omega

theorem chain_project (F : CNF) (h : 2 ≤ formulaWidth F) (ts : List Table)
    (w : Word) (hv : semanticVerify (addChain F ts) w=true) :
    semanticVerify F (w.take (formulaWidth F))=true := by
  induction ts generalizing F with
  | nil =>
    change semanticVerify F w=true at hv
    obtain ⟨hlen,_⟩ := (Selector.semantic_iff _ _).mp hv
    rw [←hlen]
    simpa using hv
  | cons t ts ih =>
    have hw := gate_width F h t
    have h' : 2 ≤ formulaWidth (addGate F t) := by omega
    have hg := ih (addGate F t) h' (by simpa [addChain] using hv)
    have hp := extension_project F (addGate F t) 0 (formulaWidth F-1)
      (by omega) (by omega) t (by intro c; simp [addGate]) _ hg
    simpa [List.take_take,hw,Nat.min_eq_left (show formulaWidth F≤formulaWidth F+1 by omega)] using hp

theorem chain_lift (F : CNF) (h : 2 ≤ formulaWidth F) (ts : List Table)
    (a : Word) (hv : semanticVerify F a=true) :
    ∃ w:Word, semanticVerify (addChain F ts) w=true ∧
      w.take (formulaWidth F)=a := by
  induction ts generalizing F a with
  | nil =>
    obtain ⟨hlen,_⟩ := (Selector.semantic_iff _ _).mp hv
    exact ⟨a, hv, by rw [←hlen]; simp⟩
  | cons t ts ih =>
    have hw := gate_width F h t
    have h' : 2 ≤ formulaWidth (addGate F t) := by omega
    obtain ⟨b,hb,hba⟩ := extension_lift F (addGate F t) 0 (formulaWidth F-1)
      (by omega) (by omega) t (by intro c; simp [addGate]) a hv
    obtain ⟨w,hwv,hwb⟩ := ih _ h' b hb
    refine ⟨w,hwv,?_⟩
    calc
      w.take (formulaWidth F) = (w.take (formulaWidth (addGate F t))).take (formulaWidth F) := by
        simp [List.take_take,hw,Nat.min_eq_left (show formulaWidth F≤formulaWidth F+1 by omega)]
      _ = a := by rw [hwb,hba]

theorem chain_marked_iff (F:CNF)(h:2≤formulaWidth F)(ts:List Table) :
    (∃ w,markedVerifierGraph (encodeCNF (addChain F ts)) w)↔
    (∃ w,markedVerifierGraph (encodeCNF F) w) := by
  constructor
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he := RawParser.formula_encoding_injective hk
    subst k
    have hs := chain_project F h ts a hv
    exact ⟨a.take (formulaWidth F)++[true],a.take (formulaWidth F),rfl,F,rfl,hs⟩
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he := RawParser.formula_encoding_injective hk
    subst k
    obtain ⟨u,hu,_⟩ := chain_lift F h ts a hv
    exact ⟨u++[true],u,rfl,addChain F ts,rfl,hu⟩


/-- Executable assignment recurrence of the native alias family. -/
def evalChain : Word → List Table → Word
  | a, [] => a
  | a, t::ts => evalChain (a++[t (a[0]?.getD false)
                                          (a[a.length-1]?.getD false)]) ts

theorem evalGate_valid (F:CNF)(h:2≤formulaWidth F)(t:Table)(a:Word)
    (ha:semanticVerify F a=true) :
    semanticVerify (addGate F t) (a++[t (a[0]?.getD false)
                                          (a[a.length-1]?.getD false)])=true := by
  obtain ⟨hlen,hbody⟩ := (Selector.semantic_iff _ _).mp ha
  have h0 : 0<a.length := by omega
  have hj : a.length-1<a.length := by omega
  let w := a++[t a[0] a[a.length-1]]
  have hw : semanticVerify (addGate F t) w=true := by
    apply (Selector.semantic_iff _ _).mpr
    constructor
    · rw [gate_width F h t]
      simp [w,hlen]
    · intro c hc
      rcases List.mem_append.mp hc with hc|hc
      · obtain ⟨l,hl,ht⟩ := hbody c hc
        refine ⟨l,hl,?_⟩
        have hi:l.zeroBasedName<a.length := by rw [hlen];exact Selector.literal_lt_width hc hl
        simpa [w,litTrue,List.getElem?_append_left hi] using ht
      · rw [←hlen] at hc
        simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc
        rcases hc with rfl|rfl|rfl|rfl <;> exact gate_clause a 0 (a.length-1) h0 hj t _ _
  simpa [w,List.getElem?_eq_getElem h0,List.getElem?_eq_getElem hj] using hw

theorem evalChain_valid (F:CNF)(h:2≤formulaWidth F)(ts:List Table)(a:Word)
    (ha:semanticVerify F a=true) :
    semanticVerify (addChain F ts) (evalChain a ts)=true ∧
      (evalChain a ts).take (formulaWidth F)=a := by
  induction ts generalizing F a with
  | nil =>
    obtain ⟨hlen,_⟩ := (Selector.semantic_iff _ _).mp ha
    exact ⟨ha,by simp [evalChain,←hlen]⟩
  | cons t ts ih =>
    let b := a++[t (a[0]?.getD false) (a[a.length-1]?.getD false)]
    have hb : semanticVerify (addGate F t) b=true := evalGate_valid F h t a ha
    have hw := gate_width F h t
    have h' : 2≤formulaWidth (addGate F t) := by omega
    obtain ⟨hv,ht⟩ := ih _ h' b hb
    constructor
    · exact hv
    · change (evalChain b ts).take (formulaWidth F)=a
      obtain ⟨hlen,_⟩ := (Selector.semantic_iff _ _).mp ha
      calc
        (evalChain b ts).take (formulaWidth F) =
          ((evalChain b ts).take (formulaWidth (addGate F t))).take (formulaWidth F) := by
            simp [List.take_take,hw,Nat.min_eq_left (show formulaWidth F≤formulaWidth F+1 by omega)]
        _ = a := by rw [ht,←hlen];simp [b]

#print axioms evalGate_valid
#print axioms evalChain_valid

#print axioms gate_width
#print axioms chain_width
#print axioms chain_project
#print axioms chain_lift
#print axioms chain_marked_iff
end ChainAlias3105
