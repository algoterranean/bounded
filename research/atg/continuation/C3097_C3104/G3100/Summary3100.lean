import Std
namespace G3100

def replay {E R : Type} (next : E→List R→R) (e : E) : Nat→List R
  | 0 => []
  | i+1 => let pre := replay next e i; pre ++ [next e pre]

/-- Preserve frozen-summary projected key circuits rather than full
    composed physical receipts. The actual receipt summaries for equal
    keys are stable by the separately justified route/witness dictionary. -/
theorem summary_prefix {E R S K : Type} (next : E→List R→R)
    (summary : R→S) (key : R→K) (project : E→List S→K)
    (a b : E) (N : Nat)
    (factor : ∀ e rs,key (next e rs)=project e (rs.map summary))
    (preserve : ∀ i<N,project a ((replay next a i).map summary)=
      project b ((replay next a i).map summary))
    (stable : ∀ i<N,
      key (next a (replay next a i))=key (next b (replay next b i)) →
      summary (next a (replay next a i))=summary (next b (replay next b i))) :
    ∀ i≤N,(replay next a i).map summary=(replay next b i).map summary := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hpre := ih (by omega)
    have hkey : key (next a (replay next a i))=key (next b (replay next b i)) := by
      rw [factor,factor,←hpre,preserve i (by omega)]
    have hs:=stable i (by omega) hkey
    simp only [replay,List.map_append,List.map_singleton,hpre,hs]

/-- Actual next-status rejection conditions may themselves be factored
    through the unchanged summary prefix. -/
theorem factored_bad_preserve {E R S : Type}
    (summary : R→S) (bad : E→List R→Bool)
    (projectBad : E→List S→Bool) (a b : E) (old new : List R)
    (factor : ∀ e rs,bad e rs=projectBad e (rs.map summary))
    (hsummary : old.map summary=new.map summary)
    (hpres : projectBad a (old.map summary)=projectBad b (old.map summary)) :
    bad a old=bad b new := by rw [factor,factor,← hsummary,hpres]

#print axioms summary_prefix
#print axioms factored_bad_preserve
end G3100
