import BinaryPVBoundedInduction

/-! Literal bounded-quantifier interface for polynomial local search.
The attained-value predicate has exactly one bounded existential
quantifier around an open PV equality. The single minimum instance
is the familiar Sigma_1^b-MIN principle. Its derivability in T₂¹ is
an external theorem (Buss--Krajicek 1994, Theorem 5.2);
the transfer below checks the formulas and semantic consequences,
not an identification of the project's calculus with textbook T₂¹. -/
namespace ATG.GeoLOCBoundedMin1098
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBoundedInduction ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 2000000

def attain {n:Nat}(B:Term n)(C:Code (n+1)):BForm (n+1):=
  .someLE (weaken B)
    (.openF (.eq (.app C (Fin.cases (.var 0) (fun j=>.var j.succ.succ))) (.var 1)))
def otherAttain {n:Nat}(B:Term n)(C:Code (n+1)):Form (n+2):=
  subst (Fin.cases (.var 0) (fun j=>.var j.succ.succ)) (bEmbed (attain B C))
def attainedBounded {n:Nat}(B U:Term n)(C:Code (n+1)):Form n:=
  .some (.and (.le (.var 0) (weaken U)) (bEmbed (attain B C)))
def minimumAttained {n:Nat}(B U:Term n)(C:Code (n+1)):Form n:=
  .some (.and (.le (.var 0) (weaken U))
    (.and (bEmbed (attain B C))
      (.all (.imp (.le (.var 0) (weaken (weaken U)))
        (.imp (otherAttain B C) (.le (.var 1) (.var 0)))))))
def minimumInstance {n:Nat}(B U:Term n)(C:Code (n+1)):Form n:=
  .imp (attainedBounded B U C) (minimumAttained B U C)
def localOptTotal {n:Nat}(B:Term n)(N C:Code (n+1)):Form n:=
  .some (.and (.le (.var 0) (weaken B))
    (.le (.app C Term.var) (.app C (Fin.cases (.app N Term.var) (fun j=>.var j.succ)))))
def rankTotal {n:Nat}(K:Term n)(R:Code (n+1)):Form n:=
  .some (.and (.le (.var 0) (weaken K)) (.eq (.app R Term.var) (weaken one)))

theorem attain_cost_value (M:Structure){n:Nat}(C:Code (n+1))(x:Env M n)
    (s c:M.Carrier):
    value M (.app C (Fin.cases (.var 0) (fun j=>.var j.succ.succ))) (extend s (extend c x)) =
      M.func C (extend s x):=by
  change M.func C _=M.func C _
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

theorem attain_sem (M:Structure){n:Nat}(x:Env M n)(B:Term n)(C:Code (n+1))(c:M.Carrier):
    Holds M (extend c x) (bEmbed (attain B C)) ↔
      ∃ s:M.Carrier,M.le s (value M B x) ∧ M.func C (extend s x)=c:=by
  unfold attain
  rw [some_sem,value_weaken]
  constructor
  · rintro ⟨s,hs,hc⟩
    refine ⟨s,hs,?_⟩
    change value M (.app C (Fin.cases (.var 0) (fun j=>.var j.succ.succ))) (extend s (extend c x))=c at hc
    rwa [attain_cost_value] at hc
  · rintro ⟨s,hs,hc⟩
    refine ⟨s,hs,?_⟩
    change value M (.app C (Fin.cases (.var 0) (fun j=>.var j.succ.succ))) (extend s (extend c x))=c
    rwa [attain_cost_value]

theorem otherAttain_sem (M:Structure){n:Nat}(x:Env M n)(B:Term n)(C:Code (n+1))(c k:M.Carrier):
    Holds M (extend k (extend c x)) (otherAttain B C) ↔
        Holds M (extend k x) (bEmbed (attain B C)):=by
  rw [otherAttain,holds_subst]
  have he:envSub M (extend k (extend c x)) (Fin.cases (.var 0) (fun j=>.var j.succ.succ))=extend k x:=by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he]

theorem attainedBounded_sem (M:Structure){n:Nat}(x:Env M n)(B U:Term n)(C:Code (n+1)):
    Holds M x (attainedBounded B U C) ↔
      ∃ c:M.Carrier,M.le c (value M U x) ∧
          ∃ s:M.Carrier,M.le s (value M B x) ∧ M.func C (extend s x)=c:=by
  simp only [attainedBounded,Holds,value,value_weaken,extend,attain_sem]
  rfl

theorem minimumAttained_sem (M:Structure){n:Nat}(x:Env M n)(B U:Term n)(C:Code (n+1)):
    Holds M x (minimumAttained B U C) ↔
      ∃ c:M.Carrier,M.le c (value M U x) ∧
        (∃ s:M.Carrier,M.le s (value M B x) ∧ M.func C (extend s x)=c) ∧
        (∀ k:M.Carrier,M.le k (value M U x)→
          (∃ s:M.Carrier,M.le s (value M B x) ∧ M.func C (extend s x)=k)→M.le c k):=by
  constructor
  · rintro ⟨c,hc,ha,hm⟩
    refine ⟨c,(by simpa only [Holds,value_weaken,value,extend] using hc),(attain_sem M x B C c).mp ha,?_⟩
    intro k hk hat
    exact hm k (by simpa only [Holds,value_weaken,value,extend] using hk)
      ((otherAttain_sem M x B C c k).mpr ((attain_sem M x B C k).mpr hat))
  · rintro ⟨c,hc,ha,hm⟩
    refine ⟨c,(by simpa only [Holds,value_weaken,value,extend] using hc),(attain_sem M x B C c).mpr ha,?_⟩
    intro k hk ha'
    exact hm k (by simpa only [Holds,value_weaken,value,extend] using hk)
      ((attain_sem M x B C k).mp ((otherAttain_sem M x B C c k).mp ha'))

theorem candidate_cost_value (M:Structure){n:Nat}(N C:Code (n+1))(x:Env M n)(s:M.Carrier):
    value M (.app C (Fin.cases (.app N Term.var) (fun j=>.var j.succ))) (extend s x)=
      M.func C (extend (M.func N (extend s x)) x):=by
  change M.func C _=M.func C _
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

theorem localOptTotal_sem (M:Structure){n:Nat}(x:Env M n)(B:Term n)(N C:Code (n+1)):
    Holds M x (localOptTotal B N C) ↔
      ∃ s:M.Carrier,M.le s (value M B x) ∧
        M.le (M.func C (extend s x)) (M.func C (extend (M.func N (extend s x)) x)):=by
  constructor
  · rintro ⟨s,hs,hopt⟩
    refine ⟨s,(by simpa only [Holds,value_weaken,value,extend] using hs),?_⟩
    change M.le (M.func C (extend s x)) (value M (.app C (Fin.cases (.app N Term.var) (fun j=>.var j.succ))) (extend s x)) at hopt
    rwa [candidate_cost_value] at hopt
  · rintro ⟨s,hs,hopt⟩
    refine ⟨s,(by simpa only [Holds,value_weaken,value,extend] using hs),?_⟩
    change M.le (M.func C (extend s x)) (value M (.app C (Fin.cases (.app N Term.var) (fun j=>.var j.succ))) (extend s x))
    rwa [candidate_cost_value]

theorem rankTotal_sem (M:Structure){n:Nat}(x:Env M n)(K:Term n)(R:Code (n+1)):
    Holds M x (rankTotal K R) ↔
      ∃ w:M.Carrier,M.le w (value M K x) ∧ M.func R (extend w x)=value M one x:=by
  simp only [rankTotal,Holds,value_weaken,value,extend]
  rfl

theorem min_implies_local (M:Structure){n:Nat}(x:Env M n)(B U:Term n)(N C:Code (n+1))
    (hmin:Holds M x (minimumInstance B U C))
    (hseed:∃ s:M.Carrier,M.le s (value M B x))
    (hN:∀ s:M.Carrier,M.le s (value M B x)→M.le (M.func N (extend s x)) (value M B x))
    (hC:∀ s:M.Carrier,M.le s (value M B x)→M.le (M.func C (extend s x)) (value M U x)):
    Holds M x (localOptTotal B N C):=by
  obtain ⟨s,hs⟩:=hseed
  have hbase : Holds M x (attainedBounded B U C):=
    (attainedBounded_sem M x B U C).mpr ⟨M.func C (extend s x),hC s hs,s,hs,rfl⟩
  have hh:Holds M x (minimumAttained B U C):=hmin hbase
  obtain ⟨c,_,⟨t,ht,hct⟩,hleast⟩:=(minimumAttained_sem M x B U C).mp hh
  have hn:=hN t ht
  let k:=M.func C (extend (M.func N (extend t x)) x)
  have hk:M.le k (value M U x):=hC _ hn
  have htgt:M.le c k:=hleast k hk ⟨M.func N (extend t x),hn,rfl⟩
  apply (localOptTotal_sem M x B N C).mpr
  exact ⟨t,ht,by rw [hct];exact htgt⟩

theorem min_implies_rank (M:Structure){n:Nat}(x:Env M n)(B U K:Term n)(N C R:Code (n+1))
    (hmin:Holds M x (minimumInstance B U C))
    (hseed:∃ s:M.Carrier,M.le s (value M B x))
    (hN:∀ s:M.Carrier,M.le s (value M B x)→M.le (M.func N (extend s x)) (value M B x))
    (hC:∀ s:M.Carrier,M.le s (value M B x)→M.le (M.func C (extend s x)) (value M U x))
    (hLift:∀ s:M.Carrier,M.le s (value M B x)→
      M.le (M.func C (extend s x)) (M.func C (extend (M.func N (extend s x)) x))→
      ∃ w:M.Carrier,M.le w (value M K x) ∧ M.func R (extend w x)=value M one x):
    Holds M x (rankTotal K R):=by
  obtain ⟨s,hs,hopt⟩:=(localOptTotal_sem M x B N C).mp
    (min_implies_local M x B U N C hmin hseed hN hC)
  exact (rankTotal_sem M x K R).mpr (hLift s hs hopt)

#print axioms attain_sem
#print axioms minimumAttained_sem
#print axioms min_implies_local
#print axioms min_implies_rank
end
end ATG.GeoLOCBoundedMin1098
