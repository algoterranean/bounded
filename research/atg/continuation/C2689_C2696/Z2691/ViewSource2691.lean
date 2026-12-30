import PaperII
import BinaryPVGrammarBits

namespace ViewSource2691
open ATG.PaperII
open ATG.BinaryPVFormation ATG.BinaryPVGrammarBits ATG.BinaryPVCut
open ATG.NonstandardStrings ATG.CanonicalStrings

def pinLit (q : Nat × Bool) : Literal := ⟨q.1,q.2⟩

def pinned (f : CNF) (p : List (Nat × Bool)) : CNF :=
  f ++ p.map (fun q => [pinLit q])

theorem fold_pin_width (p : List (Nat × Bool)) (m : Nat)
    (hp : ∀ q ∈ p, q.1 < m) :
    (p.map (fun q => [pinLit q])).foldl (fun k c=>max k (clauseWidth c)) m=m := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    have hq := hp q (by simp)
    have hp' : ∀ r∈p,r.1<m := fun r hr=>hp r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons,List.foldl_cons]
    have he : max m (clauseWidth [pinLit q])=m := by
      simp [clauseWidth,pinLit,Nat.max_eq_left (Nat.succ_le_of_lt hq)]
    rw [he]
    exact ih hp'

theorem pinned_width (f : CNF) (p : List (Nat × Bool))
    (hp : ∀ q∈p,q.1<formulaWidth f) :
    formulaWidth (pinned f p)=formulaWidth f := by
  unfold formulaWidth pinned
  rw [List.foldl_append]
  exact fold_pin_width p (formulaWidth f) hp

theorem semantic_pinned (f : CNF) (p : List (Nat × Bool)) (a : Word)
    (hp : ∀ q∈p,q.1<formulaWidth f) :
    semanticVerify (pinned f p) a = true ↔
    semanticVerify f a=true ∧ p.all (fun q=>litTrue a (pinLit q))=true := by
  unfold semanticVerify
  rw [pinned_width f p hp]
  simp [pinned,List.all_append,List.all_map, Bool.and_eq_true, and_assoc]

theorem actual_marked_pinned (f : CNF) (p : List (Nat × Bool)) (a : Word)
    (hp : ∀ q∈p,q.1<formulaWidth f) :
    RawParser.verify (encodeCNF (pinned f p)) (a++[true])=true ↔
    RawParser.verify (encodeCNF f) (a++[true])=true ∧
      p.all (fun q=>litTrue a (pinLit q))=true := by
  have h : RawParser.stripMarker (a++[true])=some a :=
    (RawParser.stripMarker_iff (a++[true]) a).mpr rfl
  simp only [RawParser.verify,RawParser.parse_complete,h]
  exact semantic_pinned f p a hp

/-- Actual formed composition through a chosen finite set of views.
The body may use arbitrary formed notation recursion. -/
theorem actual_comp_views {m n : Nat} (body : Term n)
    (views : Fin n→Term m) (x y : Args m)
    (h : ∀ i,evalTerm (views i) x=evalTerm (views i) y) :
    evalTerm (.app (.compose body) views) x=
    evalTerm (.app (.compose body) views) y := by
  change evalTerm body (fun i=>evalTerm (views i) x)=
    evalTerm body (fun i=>evalTerm (views i) y)
  rw [funext h]

theorem marked_observed_bit (a : Word) (i : Nat) (hi : i<a.length) :
    evalCode bitCode ![decodeBits (a++[true]),i]=1 ↔
    (a[i]?).getD false=true := by
  have hc : Canon (a++[true]) := by simp [Canon]
  have hbits : (decodeBits (a++[true])).bits=a++[true] :=
    decode_canon_bits _ hc
  rw [bitCode_exact,←rawBit_numeric,hbits]
  unfold rawBit
  rw [List.getElem?_append_left hi]

/-- Correct actual view values on marked assignments are identical
when source positions agree. Marker is not counted as an assignment bit. -/
theorem marked_views_equal (a b : Word) (i : Nat)
    (ha : i<a.length) (hb : i<b.length)
    (h : a[i]?=b[i]?) :
    evalCode bitCode ![decodeBits (a++[true]),i]=
    evalCode bitCode ![decodeBits (b++[true]),i] := by
  have ha' := marked_observed_bit a i ha
  have hb' := marked_observed_bit b i hb
  rw [h] at ha'
  have ea := bitCode_exact (decodeBits (a++[true])) i
  have eb := bitCode_exact (decodeBits (b++[true])) i
  by_cases he:(b[i]?).getD false=true
  · rw [ha'.mpr he,hb'.mpr he]
  · have hp : evalCode bitCode ![decodeBits (a++[true]),i]≠1 :=
      fun hx=>he (ha'.mp hx)
    have hq : evalCode bitCode ![decodeBits (b++[true]),i]≠1 :=
      fun hx=>he (hb'.mp hx)
    omega

#print axioms fold_pin_width
#print axioms pinned_width
#print axioms semantic_pinned
#print axioms actual_marked_pinned
#print axioms actual_comp_views
#print axioms marked_observed_bit
#print axioms marked_views_equal
end ViewSource2691
