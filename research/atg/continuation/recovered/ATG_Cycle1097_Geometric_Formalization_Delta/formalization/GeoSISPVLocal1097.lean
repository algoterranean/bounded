import GeoSISPVForall1097
import GeoSISMarkedTotal1096

/-! Intrinsic formed rank-local predicates and guarded pair/coordinate
scans. The coordinate reads are the actual packed rank word, not an
external matrix or valuation supplied to the verifier. -/
namespace ATG.GeoSISPVLocal1097
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.BinaryPVNamedPower ATG.BinaryPVOpenInduction ATG.BinaryPVSharpSearch1071
open ATG.BinaryPVCNCompiler (boolNum boolNum_if boolNum_le)
open ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVForall1097
open ATG.GeoSISLift1095 ATG.GeoSISPack1095 ATG.GeoSISWord1095
open ATG.GeoSISVerifier1096 ATG.GeoSISMarkedTotal1096
noncomputable section
set_option maxHeartbeats 3000000

theorem test_one {k:Nat}(p:OpenFormula k)(x:Args k):
    evalTerm (testOpen p) x=1 ↔ standardEval x p :=by
  rw [testOpen_exact,boolNum_if]
  by_cases h:standardEval x p <;> simp [h]

theorem test_bound {k:Nat}(p:OpenFormula k)(x:Args k):
    evalTerm (testOpen p) x≤1 :=by
  rw [testOpen_exact,boolNum_if]
  split <;> omega

theorem nz_iff_one {v:Nat}(h:v≤1): v≠0 ↔ v=1 :=by omega

def dimT {k:Nat}(m:Term k):Term k := add (mul (succ two) m) one
def ziT {k:Nat}(i:Term k):Term k := add one i
def tiT {k:Nat}(m i:Term k):Term k := add (add one m) i

theorem dimT_eval {k:Nat}(m:Term k)(x:Args k):
    evalTerm (dimT m) x=dim (evalTerm m x):=rfl
theorem ziT_eval {k:Nat}(i:Term k)(x:Args k):
    evalTerm (ziT i) x=zi (evalTerm i x):=rfl
theorem tiT_eval {k:Nat}(m i:Term k)(x:Args k):
    evalTerm (tiT m i) x=ti (evalTerm m x) (evalTerm i x):=by
  change 1+evalTerm m x+evalTerm i x=ti (evalTerm m x) (evalTerm i x)
  rfl

def clockD {k:Nat}(a:Term k):Term k :=
  .app clockAdd ![a,.app clockAdd ![a,.app clockAdd ![a,one]]]

theorem clockD_exact {k:Nat}(a:Term k)(x:Args k):
    (evalTerm (clockD a) x).size=3*(evalTerm a x).size+1:=by
  change (evalCode clockAdd (fun i=> evalTerm (![a,.app clockAdd ![a,.app clockAdd ![a,one]]] i) x)).size=_
  rw [eval_vec2,clockAdd_exact]
  change (evalTerm a x).size+(evalCode clockAdd (fun i=>evalTerm (![a,.app clockAdd ![a,one]] i) x)).size=_
  rw [eval_vec2,clockAdd_exact]
  change (evalTerm a x).size+((evalTerm a x).size+(evalCode clockAdd (fun i=>evalTerm (![a,one] i) x)).size)=_
  rw [eval_vec2,clockAdd_exact]
  change (evalTerm a x).size+((evalTerm a x).size+((evalTerm a x).size+Nat.size 1))=_
  rw [Nat.size_one]
  omega

theorem cellTerm_sem {k:Nat}(q cols a r i:Term k)(x:Args k)(hq:evalTerm q x≠0):
    evalTerm (cellTerm q cols a r i) x =
      readCell (evalTerm q x) (evalTerm cols x) (evalTerm a x) (evalTerm r x) (evalTerm i x) :=by
  unfold cellTerm
  rw [modTerm_exact]
  change (evalTerm a x/2^((evalTerm q x).size*(evalTerm r x*evalTerm cols x+evalTerm i x))) %
    2^((evalTerm q x).size*Nat.size 1)=_
  rw [Nat.size_one,Nat.mul_one,size_eq_bitlen _ hq]
  rfl

def rankCell {k:Nat}(q m w i j:Term k):Term k := cellTerm q (dimT m) w i j

theorem rankCell_sem {k:Nat}(q m w i j:Term k)(x:Args k)(hq:evalTerm q x≠0)
    (hi:evalTerm i x<dim (evalTerm m x))(hj:evalTerm j x<dim (evalTerm m x)):
    evalTerm (rankCell q m w i j) x=
      readWord (evalTerm q x) (evalTerm m x) (evalTerm w x) (evalTerm i x) (evalTerm j x) :=by
  rw [rankCell,cellTerm_sem _ _ _ _ _ _ hq,dimT_eval,←readWord_cell _ _ _ _ _ hi hj]

/-- The pair checks of residue, symmetry and rank, in context
    [j,i,q,n,m,a,w]. -/
def pairFormula : OpenFormula 7 :=
  let q:=Term.var 2
  let m:=Term.var 4
  let w:=Term.var 6
  let i:=Term.var 1
  let j:=Term.var 0
  let W:=rankCell q m w
  .and (.le (succ (W i j)) q)
    (.and (.eq (W i j) (W j i))
      (.eq (W i j) (modT (mul (W i z) (W z j)) q)))

def pairCheck : Term 7:=testOpen pairFormula

def pairInner : Term 6:=allT pairCheck (clockD (.var 4)) (dimT (.var 3))
def pairAll : Term 5:=allT pairInner (clockD (.var 3)) (dimT (.var 2))

def PairConstraints (q m w:Nat):Prop :=
    ∀ i, i<dim m→∀ j,j<dim m→
      readWord q m w i j<q ∧
      readWord q m w i j=readWord q m w j i ∧
      readWord q m w i j=(readWord q m w i 0*readWord q m w 0 j)%q

theorem pairCheck_exact (q n m a w i j:Nat)(hq:q≠0)(hi:i<dim m)(hj:j<dim m):
    evalTerm pairCheck (push j (push i ![q,n,m,a,w]))=1 ↔
      readWord q m w i j<q ∧
      readWord q m w i j=readWord q m w j i ∧
      readWord q m w i j=(readWord q m w i 0*readWord q m w 0 j)%q :=by
  rw [pairCheck,test_one]
  let x:=push j (push i ![q,n,m,a,w])
  let W:=rankCell (Term.var 2:Term 7) (.var 4) (.var 6)
  change (evalTerm (W (.var 1) (.var 0)) x+1≤q ∧
    evalTerm (W (.var 1) (.var 0)) x=evalTerm (W (.var 0) (.var 1)) x ∧
    evalTerm (W (.var 1) (.var 0)) x=evalTerm (modT (mul (W (.var 1) z) (W z (.var 0))) (.var 2)) x) ↔ _
  rw [modTerm_exact]
  change (evalTerm (W (.var 1) (.var 0)) x+1≤q ∧
    evalTerm (W (.var 1) (.var 0)) x=evalTerm (W (.var 0) (.var 1)) x ∧
    evalTerm (W (.var 1) (.var 0)) x=(evalTerm (W (.var 1) z) x*evalTerm (W z (.var 0)) x)%q) ↔ _
  have hpos:0<dim m:=by simp [dim]
  have hq' : evalTerm (.var 2) x≠0 := by change q≠0; exact hq
  have h1:=rankCell_sem (.var 2) (.var 4) (.var 6) (.var 1) (.var 0) (x:=x) hq' (by change i<dim m; exact hi) (by change j<dim m; exact hj)
  have h2:=rankCell_sem (.var 2) (.var 4) (.var 6) (.var 0) (.var 1) (x:=x) hq' (by change j<dim m; exact hj) (by change i<dim m; exact hi)
  have h3:=rankCell_sem (.var 2) (.var 4) (.var 6) (.var 1) z (x:=x) hq' (by change i<dim m; exact hi) (by change 0<dim m; exact hpos)
  have h4:=rankCell_sem (.var 2) (.var 4) (.var 6) z (.var 0) (x:=x) hq' (by change 0<dim m; exact hpos) (by change j<dim m; exact hj)
  change evalTerm (W (.var 1) (.var 0)) x=readWord q m w i j at h1
  change evalTerm (W (.var 0) (.var 1)) x=readWord q m w j i at h2
  change evalTerm (W (.var 1) z) x=readWord q m w i 0 at h3
  change evalTerm (W z (.var 0)) x=readWord q m w 0 j at h4
  rw [h1,h2,h3,h4]
  omega

theorem pairInner_exact (q n m a w i:Nat)(hq:q≠0)(hi:i<dim m)(hm:m≤a.size):
    evalTerm pairInner (push i ![q,n,m,a,w])=1 ↔
    ∀ j,j<dim m → readWord q m w i j<q ∧
      readWord q m w i j=readWord q m w j i ∧
      readWord q m w i j=(readWord q m w i 0*readWord q m w 0 j)%q :=by
  unfold pairInner
  rw [allT_exact,dimT_eval,clockD_exact]
  change (dim m≤3*a.size+1 ∧ ∀ j,j<dim m→evalTerm pairCheck (push j (push i ![q,n,m,a,w]))≠0) ↔ _
  have hd:dim m≤3*a.size+1:=by simp [dim];omega
  refine ⟨?_,?_⟩
  · intro h j hj
    exact (pairCheck_exact q n m a w i j hq hi hj).1
      ((nz_iff_one (test_bound pairFormula _)).1 (h.2 j hj))
  · intro h
    exact ⟨hd,fun j hj=>(nz_iff_one (test_bound pairFormula _)).2
      ((pairCheck_exact q n m a w i j hq hi hj).2 (h j hj))⟩

theorem pairAll_exact (q n m a w:Nat)(hq:q≠0)(hm:m≤a.size):
    evalTerm pairAll ![q,n,m,a,w]=1 ↔ PairConstraints q m w :=by
  unfold pairAll PairConstraints
  rw [allT_exact,dimT_eval,clockD_exact]
  change (dim m≤3*a.size+1 ∧ ∀ i,i<dim m→evalTerm pairInner (push i ![q,n,m,a,w])≠0) ↔ _
  have hd:dim m≤3*a.size+1:=by simp [dim];omega
  refine ⟨?_,?_⟩
  · intro h i hi
    exact (pairInner_exact q n m a w i hq hi hm).1
      ((nz_iff_one (allT_bound pairCheck _ _ _)).1 (h.2 i hi))
  · intro h
    exact ⟨hd,fun i hi=>(nz_iff_one (allT_bound pairCheck _ _ _)).2
      ((pairInner_exact q n m a w i hq hi hm).2 (h i hi))⟩

#print axioms cellTerm_sem
#print axioms rankCell_sem
#print axioms pairAll_exact
end
end ATG.GeoSISPVLocal1097
