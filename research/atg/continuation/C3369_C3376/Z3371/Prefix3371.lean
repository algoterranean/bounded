import Prefix3323
namespace ATG.PaperII.Prefix3371
open ATG.PaperII ATG.PaperII.Prefix3323 Selector

/-- Deterministic linear scan of actual witness suffix, not SAT search. -/
def firstFalse : Word→Option Nat
  | []=>none
  | false::_=>some 0
  | true::xs=>(firstFalse xs).map (·+1)

theorem firstFalse_spec (s:Word):
    match firstFalse s with
    | none=>s=List.replicate s.length true
    | some j=>∃r,s=List.replicate j true++false::r:=by
  induction s with
  | nil=>rfl
  | cons b bs ih=>
    cases b
    · simp [firstFalse]
    · cases hh:firstFalse bs with
      | none=>
        rw [hh] at ih
        simp only [firstFalse,hh,Option.map_none,List.length_cons,List.replicate_succ]
        rw [ih]
        simp
      | some j=>
        rw [hh] at ih
        obtain ⟨r,hr⟩:=ih
        simp only [firstFalse,hh,Option.map_some,List.replicate_succ,List.cons_append,List.cons.injEq,true_and]
        exact ⟨r,hr⟩

theorem take_append_full (p a:Word)(k:Nat):
    (p++a).take (p.length+k) = p++a.take k:=by
  induction p with
  | nil=>simp
  | cons b p ih=>simp [Nat.succ_add,List.take,ih]

/-- Given an actual witness of the last YES prefix, compare its first n
bits with the greedy output, whose suffix after that YES is all ones.
If unequal there is an actual earlier zero-child prefix satisfied by
the SAME witness. Auxiliaries after n are not queried or reconstructed. -/
theorem last_yes_zero_child(f:CNF)(p a:Word)(n:Nat)
    (hn:p.length≤n)(hw:n≤formulaWidth f)
    (hV:RawParser.verify (rawQuery (encodeCNF f) p) (a++[true])=true)
    (hbad:a.take n≠p++List.replicate (n-p.length) true):
    ∃ j, j<n-p.length ∧
      firstFalse ((a.drop p.length).take (n-p.length))=some j ∧
      RawParser.verify
        (rawQuery (encodeCNF f) (p++List.replicate j true++[false]))
        (a++[true])=true :=by
  obtain ⟨hbase,hpref⟩:=(raw_query_exact f p a (by omega)).mp hV
  have hraw:semanticVerify f a=true:=by
    simpa [RawParser.verify,RawParser.parse_complete,(RawParser.stripMarker_iff _ _).mpr rfl] using hbase
  have hlen:a.length=formulaWidth f:=((semantic_iff _ _).mp hraw).1
  have ht:= (prefix_iff_take p a).mp hpref
  let k:=n-p.length
  let tail:=a.drop p.length
  let s:=tail.take k
  have ha:a=p++tail:=by
    have h:=List.take_append_drop p.length a
    rw [ht] at h
    exact h.symm
  have hslen:s.length=k:=by
    simp [s,tail,List.length_take,List.length_drop,k, Nat.min_eq_left (by omega : n-p.length≤a.length-p.length)]
  have htake:a.take n=p++s:=by
    rw [ha,show n=p.length+k by unfold k;omega,take_append_full]
  have hspec:=firstFalse_spec s
  cases he:firstFalse s with
  | none=>
    rw [he] at hspec
    rw [htake,hspec,hslen] at hbad
    exact False.elim (hbad rfl)
  | some j=>
    rw [he] at hspec
    obtain ⟨r,hr⟩:=hspec
    have hj:j<k:=by
      have h:=congrArg List.length hr
      simp at h
      omega
    have hfull:tail=s++tail.drop k:= (List.take_append_drop k tail).symm
    have hprefix:a=(p++List.replicate j true++[false])++(r++tail.drop k):=by
      calc
        a = p++tail := ha
        _ = p++(s++tail.drop k) := congrArg (p++·) hfull
        _ = _ := by rw [hr]; simp [List.append_assoc]
    have hplen:(p++List.replicate j true++[false]).length≤formulaWidth f:=by
      simp; unfold k at hj; omega
    have hp: prefixEq (p++List.replicate j true++[false]) a:=by
      apply (prefix_iff_take _ _).mpr
      rw [hprefix]
      simpa using take_append_full (p++List.replicate j true++[false]) (r++tail.drop k) 0
    refine ⟨j,hj,rfl,(raw_query_exact f _ a hplen).mpr ⟨hbase,hp⟩⟩

/-- Arbitrary actual marked last-YES Val payload, rather than a chosen
raw assignment: extract the literal marker body and reuse the same w. -/
theorem last_yes_marked(f:CNF)(p w:Word)(n:Nat)
    (hn:p.length≤n)(hw:n≤formulaWidth f)
    (hV:RawParser.verify (rawQuery (encodeCNF f) p) w=true)
    (hbad:((RawParser.stripMarker w).getD []).take n≠
      p++List.replicate (n-p.length) true):
    ∃ j, j<n-p.length ∧
      RawParser.verify
        (rawQuery (encodeCNF f) (p++List.replicate j true++[false])) w=true:=by
  obtain ⟨a,ha,_,_,_⟩:=(RawParser.verify_iff _ _).mp hV
  have hh:RawParser.stripMarker w=some a:=(RawParser.stripMarker_iff _ _).mpr ha
  rw [hh] at hbad
  rw [←ha] at hV ⊢
  obtain ⟨j,hj,he,hv⟩:=last_yes_zero_child f p a n hn hw hV hbad
  exact ⟨j,hj,hv⟩

#print axioms firstFalse_spec
#print axioms take_append_full
#print axioms last_yes_zero_child
#print axioms last_yes_marked
end ATG.PaperII.Prefix3371
