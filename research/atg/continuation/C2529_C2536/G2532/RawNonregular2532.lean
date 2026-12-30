import PaperII
namespace ATG.PA2532.Raw
open ATG.PaperII

def pos (i : Nat) : Literal := ⟨i,true⟩
def neg (i : Nat) : Literal := ⟨i,false⟩
def pre (i : Nat) : Word := encodeClause [pos i]
def post (i : Nat) : Word := encodeClause [neg i] ++ [true]
def pairF (i j : Nat) : CNF := [[pos i],[neg j]]
def rawSAT (w : Word) : Prop := ∃ a, rawVerifierGraph w a
def assignment (i j : Nat) : Word :=
  (List.range (max (i+1) (j+1))).map (fun k => k==i)

theorem pair_encoding (i j : Nat) : encodeCNF (pairF i j)=pre i++post j := by
  simp [encodeCNF,pairF,pre,post,List.append_assoc]

theorem pair_semantics_same (i : Nat) (a : Word) :
    semanticVerify (pairF i i) a=false := by
  unfold semanticVerify pairF
  cases h : a[i]? with
  | none => simp [pos,neg,litTrue,h]
  | some b => cases b <;> simp [pos,neg,litTrue,h]

theorem pair_semantics_diff {i j : Nat} (h : i≠j) :
    semanticVerify (pairF i j) (assignment i j)=true := by
  have hi : i < max (i+1) (j+1) := by omega
  have hj : j < max (i+1) (j+1) := by omega
  have hji : (j==i)=false := by simpa using Ne.symm h
  have hwi : (assignment i j)[i]?=some true := by
    unfold assignment
    rw [List.getElem?_map,List.getElem?_range hi]
    simp
  have hwj : (assignment i j)[j]?=some false := by
    unfold assignment
    rw [List.getElem?_map,List.getElem?_range hj]
    simp [hji]
  have hlen : (assignment i j).length = formulaWidth (pairF i j) := by
    simp [assignment,formulaWidth,clauseWidth,pairF,pos,neg]
  simp [semanticVerify,hlen,pairF,pos,neg,litTrue,hwi,hwj]

theorem pair_same_not_sat (i : Nat) : ¬rawSAT (pre i++post i) := by
  rintro ⟨a,f,hf,htrue⟩
  have he : f=pairF i i := by
    have h1:= RawParser.parse_complete f
    rw [hf,←pair_encoding,RawParser.parse_complete] at h1
    exact Option.some.inj h1.symm
  subst f
  rw [pair_semantics_same] at htrue
  contradiction

theorem pair_diff_sat {i j : Nat} (h : i≠j) : rawSAT (pre i++post j) :=
  ⟨assignment i j,pairF i j,pair_encoding i j,pair_semantics_diff h⟩

/-- Actual prefix-state separation for every DFA accepting literal raw SAT.
The final external finite pigeonhole contradiction is elementary in PA. -/
theorem distinct_prefix_states {S : Type} (start : S) (step : S→Bool→S)
    (accept : S→Bool)
    (correct : ∀ w, accept (w.foldl step start)=true ↔ rawSAT w)
    {i j : Nat} (h : i≠j) :
    (pre i).foldl step start ≠ (pre j).foldl step start := by
  intro he
  have ys := (correct (pre j++post i)).mpr (pair_diff_sat (Ne.symm h))
  have ns : accept ((pre i++post i).foldl step start)=true := by
    simpa only [List.foldl_append,he] using ys
  exact pair_same_not_sat i ((correct _).mp ns)

#print axioms pair_encoding
#print axioms pair_semantics_same
#print axioms pair_semantics_diff
#print axioms pair_same_not_sat
#print axioms pair_diff_sat
#print axioms distinct_prefix_states
end ATG.PA2532.Raw
