import Signed3477
import Backdoor3469
namespace ATG.R3485
open ATG.PaperII ATG.R3469 ATG.R3477
open NativeERSound2537 (Clause Lit flip same resolve)

def admissible (w:Nat)(C:Clause):Prop:=
 C.length≤w ∧ C.Nodup ∧ ∀p∈C,flip p∉C

-- The derivation grammar has exactly literal original occurrence axioms
-- and native resolution, with permitted set normalization.
inductive Narrow (db:List Clause)(w:Nat):Clause→Prop
 | ax {C D} : D∈db → same D C=true → admissible w C → Narrow db w C
 | res {A B C p}: Narrow db w A → Narrow db w B →
   p∈A → flip p∈B → same (resolve A B p) C=true →
   admissible w C → Narrow db w C

def represented (out:List Clause)(C:Clause):Prop:=∃D∈out,same D C=true

def saturated(db:List Clause)(w:Nat)(out:List Clause):Prop:=
 (∀C D,D∈db→same D C=true→admissible w C→represented out C) ∧
 (∀A B C p,represented out A→represented out B→p∈A→flip p∈B→
    same (resolve A B p) C=true→admissible w C→represented out C)

theorem saturation_complete {db w out C}(h:saturated db w out)
 (d:Narrow db w C):represented out C:=by
 induction d with
 | ax h1 h2 h3=>exact h.1 _ _ h1 h2 h3
 | res _ _ hp hflip hn ha ih1 ih2=>exact h.2 _ _ _ _ ih1 ih2 hp hflip hn ha

theorem empty_detected (out:List Clause)(h:represented out []):[]∈out:=by
 obtain ⟨D,hd,hs⟩:=h
 cases D with
 | nil=>exact hd
 | cons p tail=>simp [same,NativeERSound2537.subset] at hs

def prefixAssign (p:Word):Assignment:=fun j=>p[j]?.getD false
def resid (f:CNF)(p:Word):CNF:=restriction (List.range p.length) (prefixAssign p) f
def prefixAgrees (p:Word)(u:Assignment):Prop:=
 ∀ j,j<p.length→u j=prefixAssign p j

theorem prefix_extend (p:Word)(u:Assignment)(h:prefixAgrees p u):
 extend (List.range p.length) (prefixAssign p) u=u:=by
 funext j
 by_cases hj:j<p.length
 · simp [extend,hj,h j hj]
 · simp [extend,hj]

theorem residual_sat_of_prefixAgrees (f:CNF)(p:Word)(u:Assignment)
 (hm:prefixAgrees p u)(hs:sat f u):sat (resid f p) u:=by
 unfold resid
 apply (restriction_correct _ _ _ _).mp
 rw [prefix_extend p u hm]
 exact hs

theorem actual_prefix_proof_excludes (f:CNF)(p proof:Word)
 (hc:histER (encodeCNF (resid f p)) proof=true):
 ¬∃u,prefixAgrees p u∧sat f u:=by
 rintro ⟨u,hm,hs⟩
 have hr:=residual_sat_of_prefixAgrees f p u hm hs
 have hv:= (dense_raw_verify (resid f p) u).mpr hr
 rw [histER_excludes_val _ _ _ hc] at hv
 contradiction

-- Exact untrusted oracle proof validation for a residual. Missing or
-- malformed proof is "not yet refuted", not a SAT decision.
def refuted (f:CNF)(oracle:Word→Option Word)(p:Word):Bool:=
 match oracle p with
 | none=>false
 | some proof=>histER (encodeCNF (resid f p)) proof

theorem no_false_prefix_refutation (f:CNF)(oracle:Word→Option Word)
 (p:Word)(u:Assignment)(hm:prefixAgrees p u)(hs:sat f u):
 refuted f oracle p=false:=by
 cases ho:oracle p with
 | none=>simp [refuted,ho]
 | some proof=>
   simp only [refuted,ho]
   cases hb:histER (encodeCNF (resid f p)) proof
   · rfl
   · exact False.elim (actual_prefix_proof_excludes f p proof hb ⟨u,hm,hs⟩)

def walk (test:Word→Bool):Nat→Word→Word
 | 0,p=>p
 | n+1,p=>walk test n (p++[test (p++[false])])

def along (test:Word→Bool):Word→Word→Prop
 | _,[]=>True
 | p,b::bs=>test (p++[false])=b ∧ along test (p++[b]) bs

theorem walk_exact (test:Word→Bool)(p tail:Word)(h:along test p tail):
 walk test tail.length p=p++tail:=by
 induction tail generalizing p with
 | nil=>simp [walk]
 | cons b bs ih=>
   rcases h with ⟨hb,ht⟩
   simp only [List.length_cons,walk,hb]
   rw [ih _ ht]
   simp [List.append_assoc]

-- Split obligations: zeros only need a real witness extending this
-- branch; ones need a supplied actual ER refutation of the zero child.
def localCoverage (f:CNF)(oracle:Word→Option Word):Word→Word→Prop
 | _,[]=>True
 | p,b::bs=>
   (if b then refuted f oracle (p++[false])=true
    else ∃u,prefixAgrees (p++[false]) u∧sat f u) ∧
   localCoverage f oracle (p++[b]) bs

theorem coverage_along (f:CNF)(oracle:Word→Option Word)(p tail:Word)
 (h:localCoverage f oracle p tail):along (refuted f oracle) p tail:=by
 induction tail generalizing p with
 | nil=>trivial
 | cons b bs ih=>
   rcases h with ⟨hb,ht⟩
   refine ⟨?_,ih _ ht⟩
   cases b
   · obtain ⟨u,hm,hs⟩:=hb
     exact no_false_prefix_refutation f oracle _ u hm hs
   · exact hb

theorem actual_covered_walk (f:CNF)(oracle:Word→Option Word)(target:Word)
 (h:localCoverage f oracle [] target):
 walk (refuted f oracle) target.length []=target:=by
 simpa using walk_exact (refuted f oracle) [] target (coverage_along f oracle [] target h)

#print axioms saturation_complete
#print axioms empty_detected
#print axioms prefix_extend
#print axioms residual_sat_of_prefixAgrees
#print axioms actual_prefix_proof_excludes
#print axioms no_false_prefix_refutation
#print axioms walk_exact
#print axioms coverage_along
#print axioms actual_covered_walk
end ATG.R3485
