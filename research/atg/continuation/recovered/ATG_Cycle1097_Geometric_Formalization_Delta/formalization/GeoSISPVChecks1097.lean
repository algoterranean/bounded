import GeoSISPVLocal1097
import GeoSISPVSums1097

/-! Intrinsic bounded coordinate, row and marked input checks. -/
namespace ATG.GeoSISPVChecks1097
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVCut
open ATG.BinaryPVNamedPower ATG.BinaryPVOpenInduction ATG.BinaryPVSharpSearch1071
open ATG.GeoSISPVArithmetic1096 ATG.GeoSISPVForall1097 ATG.GeoSISPVLocal1097
open ATG.GeoSISPVSums1097 (rowCode nonzeroCode rowCode_exact nonzeroCode_exact chooseTerm_exact)
open ATG.GeoSISLift1095 ATG.GeoSISPack1095 ATG.GeoSISWord1095
open ATG.GeoSISVerifier1096 ATG.GeoSISMarkedTotal1096
noncomputable section
set_option maxHeartbeats 3000000

def coordinateFormula : OpenFormula 6 :=
  let i:=Term.var 0
  let q:=Term.var 1
  let m:=Term.var 3
  let w:=Term.var 5
  let W:=rankCell q m w
  .and (.eq (W z (tiT m i)) (W (ziT i) (ziT i)))
    (.eq (W (tiT m i) (ziT i)) (W z (ziT i)))
def coordinateCheck : Term 6:=testOpen coordinateFormula
def coordinateAll : Term 5:=allT coordinateCheck (.var 3) (.var 2)

def CoordConstraints (q m w:Nat):Prop :=
  (∀ i,i<m→ readWord q m w 0 (ti m i)=readWord q m w (zi i) (zi i)) ∧
  (∀ i,i<m→ readWord q m w (ti m i) (zi i)=readWord q m w 0 (zi i))

theorem coordinateCheck_exact (q n m a w i:Nat)(hq:q≠0)(hi:i<m):
    evalTerm coordinateCheck (push i ![q,n,m,a,w])=1 ↔
      readWord q m w 0 (ti m i)=readWord q m w (zi i) (zi i) ∧
      readWord q m w (ti m i) (zi i)=readWord q m w 0 (zi i) :=by
  rw [coordinateCheck,test_one]
  let x:=push i ![q,n,m,a,w]
  let W:=rankCell (Term.var 1:Term 6) (.var 3) (.var 5)
  change (evalTerm (W z (tiT (.var 3) (.var 0))) x=
    evalTerm (W (ziT (.var 0)) (ziT (.var 0))) x ∧
    evalTerm (W (tiT (.var 3) (.var 0)) (ziT (.var 0))) x=
      evalTerm (W z (ziT (.var 0))) x) ↔ _
  have hq':evalTerm (.var 1) x≠0:=hq
  have hz:evalTerm (ziT (.var 0)) x=zi i:=ziT_eval _ _
  have ht:evalTerm (tiT (.var 3) (.var 0)) x=ti m i:=tiT_eval _ _ _
  have h0:evalTerm z x<dim (evalTerm (.var 3) x):=by change 0<dim m; simp [dim]
  have hz':evalTerm (ziT (.var 0)) x<dim (evalTerm (.var 3) x):=by rw [hz];change zi i<dim m;simp [zi,dim];omega
  have ht':evalTerm (tiT (.var 3) (.var 0)) x<dim (evalTerm (.var 3) x):=by rw [ht];change ti m i<dim m;simp [ti,dim];omega
  have h1:=rankCell_sem (.var 1) (.var 3) (.var 5) z (tiT (.var 3) (.var 0)) x hq' h0 ht'
  have h2:=rankCell_sem (.var 1) (.var 3) (.var 5) (ziT (.var 0)) (ziT (.var 0)) x hq' hz' hz'
  have h3:=rankCell_sem (.var 1) (.var 3) (.var 5) (tiT (.var 3) (.var 0)) (ziT (.var 0)) x hq' ht' hz'
  have h4:=rankCell_sem (.var 1) (.var 3) (.var 5) z (ziT (.var 0)) x hq' h0 hz'
  rw [ht] at h1 h3
  rw [hz] at h2 h3 h4
  change evalTerm (W z (tiT (.var 3) (.var 0))) x=readWord q m w 0 (ti m i) at h1
  change evalTerm (W (ziT (.var 0)) (ziT (.var 0))) x=readWord q m w (zi i) (zi i) at h2
  change evalTerm (W (tiT (.var 3) (.var 0)) (ziT (.var 0))) x=readWord q m w (ti m i) (zi i) at h3
  change evalTerm (W z (ziT (.var 0))) x=readWord q m w 0 (zi i) at h4
  rw [h1,h2,h3,h4]

theorem coordinateAll_exact (q n m a w:Nat)(hq:q≠0)(hm:m≤a.size):
    evalTerm coordinateAll ![q,n,m,a,w]=1 ↔ CoordConstraints q m w :=by
  unfold coordinateAll CoordConstraints
  rw [allT_exact]
  change (m≤a.size∧∀ i,i<m→evalTerm coordinateCheck (push i ![q,n,m,a,w])≠0) ↔ _
  constructor
  · intro h
    exact ⟨fun i hi=>((coordinateCheck_exact q n m a w i hq hi).1
      ((nz_iff_one (test_bound coordinateFormula _)).1 (h.2 i hi))).1,
      fun i hi=>((coordinateCheck_exact q n m a w i hq hi).1
      ((nz_iff_one (test_bound coordinateFormula _)).1 (h.2 i hi))).2⟩
  · intro h
    exact ⟨hm,fun i hi=>(nz_iff_one (test_bound coordinateFormula _)).2
      ((coordinateCheck_exact q n m a w i hq hi).2 ⟨h.1 i hi,h.2 i hi⟩)⟩

def chartFormula : OpenFormula 5 :=
  .eq (rankCell (.var 0) (.var 2) (.var 4) z z) one
def chartCheck : Term 5:=testOpen chartFormula
theorem chartCheck_exact (q n m a w:Nat)(hq:q≠0):
    evalTerm chartCheck ![q,n,m,a,w]=1 ↔ readWord q m w 0 0=1 :=by
  rw [chartCheck,test_one]
  change evalTerm (rankCell (.var 0) (.var 2) (.var 4) z z) ![q,n,m,a,w]=1 ↔ _
  rw [rankCell_sem (.var 0) (.var 2) (.var 4) z z ![q,n,m,a,w] (by change q≠0;exact hq) (by change 0<dim m;simp [dim]) (by change 0<dim m;simp [dim])]
  rfl

def rowFormula : OpenFormula 6 :=
  .eq (.app rowCode ![.var 1,.var 3,.var 4,.var 5,.var 0]) z
def rowCheck : Term 6:=testOpen rowFormula
def rowAll : Term 5:=allT rowCheck (.var 3) (.var 1)

theorem rowCheck_exact (q n m a w r:Nat)(hq:q≠0)(hm:m≤a.size):
    evalTerm rowCheck (push r ![q,n,m,a,w])=1 ↔
    weighted m (readCell q m a r) (fun i=>readWord q m w 0 (zi i))%q=0 :=by
  rw [rowCheck,test_one]
  change evalCode rowCode (fun j=>evalTerm (![.var 1,.var 3,.var 4,.var 5,.var 0] j)
      (push r ![q,n,m,a,w]))=0 ↔ _
  rw [ATG.GeoSISPVSums1097.eval_vec5]
  change evalCode rowCode ![q,m,a,w,r]=0 ↔ _
  rw [rowCode_exact q m a w r hq hm]

theorem rowAll_exact (q n m a w:Nat)(hq:q≠0)(hm:m≤a.size)(hn:n≤a.size):
    evalTerm rowAll ![q,n,m,a,w]=1 ↔
    ∀ r,r<n→ weighted m (readCell q m a r) (fun i=>readWord q m w 0 (zi i))%q=0 :=by
  unfold rowAll
  rw [allT_exact]
  change (n≤a.size ∧ ∀ r,r<n→evalTerm rowCheck (push r ![q,n,m,a,w])≠0) ↔ _
  constructor
  · intro h r hr
    exact (rowCheck_exact q n m a w r hq hm).1
      ((nz_iff_one (test_bound rowFormula _)).1 (h.2 r hr))
  · intro h
    exact ⟨hn,fun r hr=>(nz_iff_one (test_bound rowFormula _)).2
      ((rowCheck_exact q n m a w r hq hm).2 (h r hr))⟩

def nonzeroFormula : OpenFormula 5:=
  .eq (.app nonzeroCode ![.var 0,.var 2,.var 3,.var 4]) one
def nonzeroCheck : Term 5:=testOpen nonzeroFormula

theorem nonzeroCheck_exact (q n m a w:Nat)(hq:q≠0)(hm:m≤a.size):
    evalTerm nonzeroCheck ![q,n,m,a,w]=1 ↔
    sumN m (fun i=>readWord q m w (zi i) (ui m i))%q=1 :=by
  rw [nonzeroCheck,test_one]
  change evalCode nonzeroCode (fun j=>evalTerm (![.var 0,.var 2,.var 3,.var 4] j) ![q,n,m,a,w])=1 ↔ _
  have he:(fun j=>evalTerm (![.var 0,.var 2,.var 3,.var 4] j) ![q,n,m,a,w])=![q,m,a,w]:=by
    funext j; fin_cases j <;> rfl
  rw [he,nonzeroCode_exact q m a w hq hm]

def inputFormula : OpenFormula 7 :=
  .le (succ (cellTerm (.var 2) (.var 4) (.var 5) (.var 1) (.var 0))) (.var 2)
def inputCheck : Term 7:=testOpen inputFormula
def inputInner : Term 6:=allT inputCheck (.var 4) (.var 3)
def inputAll : Term 5:=allT inputInner (.var 3) (.var 1)

theorem inputCheck_exact (q n m a w r i:Nat)(hq:q≠0):
    evalTerm inputCheck (push i (push r ![q,n,m,a,w]))=1 ↔ readCell q m a r i<q :=by
  rw [inputCheck,test_one]
  let x:=push i (push r ![q,n,m,a,w])
  change evalTerm (cellTerm (.var 2) (.var 4) (.var 5) (.var 1) (.var 0)) x+1≤q ↔ _
  have h:=cellTerm_sem (.var 2) (.var 4) (.var 5) (.var 1) (.var 0) x (by change q≠0;exact hq)
  change evalTerm (cellTerm (.var 2) (.var 4) (.var 5) (.var 1) (.var 0)) x=readCell q m a r i at h
  rw [h]
  omega

theorem inputInner_exact (q n m a w r:Nat)(hq:q≠0)(hm:m≤a.size):
    evalTerm inputInner (push r ![q,n,m,a,w])=1 ↔
      ∀ i,i<m→ readCell q m a r i<q :=by
  unfold inputInner
  rw [allT_exact]
  change (m≤a.size∧∀ i,i<m→evalTerm inputCheck (push i (push r ![q,n,m,a,w]))≠0) ↔ _
  constructor
  · intro h i hi
    exact (inputCheck_exact q n m a w r i hq).1
      ((nz_iff_one (test_bound inputFormula _)).1 (h.2 i hi))
  · intro h
    exact ⟨hm,fun i hi=>(nz_iff_one (test_bound inputFormula _)).2
      ((inputCheck_exact q n m a w r i hq).2 (h i hi))⟩

theorem inputAll_exact (q n m a w:Nat)(hq:q≠0)(hm:m≤a.size)(hn:n≤a.size):
    evalTerm inputAll ![q,n,m,a,w]=1 ↔
      ∀ r,r<n→∀ i,i<m→ readCell q m a r i<q :=by
  unfold inputAll
  rw [allT_exact]
  change (n≤a.size∧∀ r,r<n→evalTerm inputInner (push r ![q,n,m,a,w])≠0) ↔ _
  constructor
  · intro h r hr
    exact (inputInner_exact q n m a w r hq hm).1
      ((nz_iff_one (allT_bound inputCheck _ _ _)).1 (h.2 r hr))
  · intro h
    exact ⟨hn,fun r hr=>(nz_iff_one (allT_bound inputCheck _ _ _)).2
      ((inputInner_exact q n m a w r hq hm).2 (h r hr))⟩

#print axioms coordinateAll_exact
#print axioms chartCheck_exact
#print axioms rowAll_exact
#print axioms nonzeroCheck_exact
#print axioms inputAll_exact
end
end ATG.GeoSISPVChecks1097
