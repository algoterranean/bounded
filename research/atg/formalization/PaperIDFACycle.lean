import PaperIDFASplice

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 5000000
variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)

def Injection (M : Model) (m : M.Num) (Z : M.Str) : Prop :=
  (∀ i,M.le i m→OneHot M m i Z) ∧
    ∀ i j r,M.le i m→M.le j m→strict M r m→row M m i r Z→row M m j r Z→i=j

def CycleUp (M : Model) (m i j : M.Num) : Prop :=
  (i=m∧j=M.zero)∨(strict M i m∧j=suc M i)

def Cycle (M : Model) (m i j : M.Num) (up : Bool) : Prop :=
  if up then CycleUp M m i j else CycleUp M m j i

def cycleEdge (M : Model) (m : M.Num) (Z : M.Str) (up : Bool) (u v : M.Num) : Prop :=
  (∃ i j,M.le i m∧M.le j m∧row M m i u Z∧Cycle M m i j up∧row M m j v Z)∨
    ((¬∃ i,M.le i m∧row M m i u Z)∧row M m M.zero v Z)

def cycleUpF (m i j : E) : P :=
  or (and (eq i m) (eq j zero)) (and (lt i m) (eq j (succ i)))

def cycleF (m i j : E) (up : Bool) : P :=
  if up then cycleUpF m i j else cycleUpF m j i

def cycleEdgeF (m u v : E) (up : Bool) : P :=
  or (existsN m fun i=>existsN m fun j=>and (atRow m i u 0)
    (and (cycleF m i j up) (atRow m j v 0)))
    (and (not (existsN m fun i=>atRow m i u 0)) (atRow m zero v 0))

def cycleBit (up : Bool) : Formula :=
  (existsN (free 1) fun u=>existsN (free 1) fun v=>
    and (lt u (free 1)) (and (lt v (free 1))
      (and (eq (free 0) (addr (free 1) u v)) (cycleEdgeF (free 1) u v up)))) 0

theorem cycleBit_sem (M : Model) (m x : M.Num) (Z : M.Str) (up : Bool) :
    Eval M (push x (fun _=>m)) (fun _=>Z) (cycleBit up) ↔
    ∃ u v,strict M u m∧strict M v m∧x=M.add (M.mul u m) v∧cycleEdge M m Z up u v := by
  cases up <;> simp only [cycleBit,cycleEdgeF,cycleF,cycleUpF,atRow,addr,free,bit,lt,le,eq,
    NativeFormula.and,NativeFormula.or,NativeFormula.not,existsN,add,mul,zero,one,succ,
    Eval,evalTerm,push,cycleEdge,Cycle,CycleUp,strict,row,suc,if_true,if_false,Bool.false_eq_true]
  all_goals
    constructor
    · rintro ⟨u,hu,v,hv,hu',hv',he,hE⟩
      refine ⟨u,v,hu',hv',he,?_⟩
      rcases hE with ⟨i,hi,j,hj,hiB,hC,hjB⟩|⟨hn,hB⟩
      · exact Or.inl ⟨i,j,hi,hj,hiB,hC,hjB⟩
      · exact Or.inr ⟨hn,hB⟩
    · rintro ⟨u,v,hu,hv,he,hE⟩
      refine ⟨u,hu.1,v,hv.1,hu,hv,he,?_⟩
      rcases hE with ⟨i,j,hi,hj,hiB,hC,hjB⟩|⟨hn,hB⟩
      · exact Or.inl ⟨i,hi,j,hj,hiB,hC,hjB⟩
      · exact Or.inr ⟨hn,hB⟩

include F B S
theorem cycleUp_total (m i : M.Num) (hi : M.le i m) :
    ∃ j,M.le j m∧CycleUp M m i j∧∀ k,M.le k m→CycleUp M m i k→k=j := by
  by_cases he:i=m
  · refine ⟨M.zero,F.B9 _,Or.inl ⟨he,rfl⟩,?_⟩
    intro k _ hk
    rcases hk with hk|hk
    · exact hk.2
    · exact False.elim (hk.1.2 he)
  · refine ⟨suc M i,suc_le_of_strict F _ _ ⟨hi,he⟩,Or.inr ⟨⟨hi,he⟩,rfl⟩,?_⟩
    intro k _ hk
    rcases hk with hk|hk
    · exact False.elim (he hk.1)
    · exact hk.2

theorem cycleDown_total (m i : M.Num) (hi : M.le i m) :
    ∃ j,M.le j m∧CycleUp M m j i∧∀ k,M.le k m→CycleUp M m k i→k=j := by
  by_cases he:i=M.zero
  · refine ⟨m,le_refl F _,Or.inl ⟨rfl,he⟩,?_⟩
    intro k _ hk
    rcases hk with hk|hk
    · exact hk.1
    · exact False.elim (F.B1 k (hk.2.symm.trans he))
  · obtain ⟨j,hj,hji⟩:=F.B12 i he
    have hjm : strict M j m := strict_le_trans F B S _ _ _ ⟨hj,fun e=>neq_suc_self F j (e.trans hji.symm)⟩ hi
    refine ⟨j,hjm.1,Or.inr ⟨hjm,hji.symm⟩,?_⟩
    intro k _ hk
    rcases hk with hk|hk
    · exact False.elim (he hk.2)
    · exact F.B2 _ _ (hk.2.symm.trans hji.symm)

theorem cycle_total (m i : M.Num) (hi : M.le i m) (up : Bool) :
    ∃ j,M.le j m∧Cycle M m i j up∧∀ k,M.le k m→Cycle M m i k up→k=j := by
  cases up
  · exact cycleDown_total F B S m i hi
  · exact cycleUp_total F B S m i hi

theorem not_php_injection (hp : ¬PHP M) : ∃ m Z,Injection M m Z := by
  classical
  apply Classical.byContradiction
  intro hNo
  apply hp
  intro m Z hRows
  apply Classical.byContradiction
  intro hColl
  apply hNo
  refine ⟨m,Z,hRows,?_⟩
  intro i j r hi hj hr hu hv
  apply Classical.byContradiction
  intro he
  rcases F.B10 i j with h|h
  · exact hColl ⟨i,j,r,hi,hj,⟨h,he⟩,hr,hu,hv⟩
  · exact hColl ⟨j,i,r,hj,hi,⟨h,Ne.symm he⟩,hr,hv,hu⟩

theorem cycle_edge_total {m : M.Num} {Z : M.Str} (hinj : Injection M m Z)
    (u : M.Num) (hu : strict M u m) (up : Bool) :
    ∃ v,strict M v m∧cycleEdge M m Z up u v∧
      ∀ w,strict M w m→cycleEdge M m Z up u w→w=v := by
  classical
  by_cases hi : ∃ i,M.le i m∧row M m i u Z
  · obtain ⟨i,him,hib⟩:=hi
    obtain ⟨j,hjm,hcy,hUniq⟩:=cycle_total F B S _ _ him up
    obtain ⟨v,hv,hvb,hVuniq⟩:=hinj.1 j hjm
    refine ⟨v,hv,Or.inl ⟨i,j,him,hjm,hib,hcy,hvb⟩,?_⟩
    intro w hw hEdge
    rcases hEdge with ⟨i',j',hi',hj',hiB,hC,hWB⟩|⟨hNo,_⟩
    · have hEq:=hinj.2 _ _ _ hi' him hu hiB hib
      subst i'
      have hEqJ:=hUniq _ hj' hC
      subst j'
      exact hVuniq _ hw hWB
    · exact False.elim (hNo ⟨i,him,hib⟩)
  · obtain ⟨v,hv,hvb,hVuniq⟩:=hinj.1 M.zero (F.B9 _)
    refine ⟨v,hv,Or.inr ⟨hi,hvb⟩,?_⟩
    intro w hw hEdge
    rcases hEdge with ⟨i',j',hi',hj',hiB,hC,hWB⟩|⟨_,hWB⟩
    · exact False.elim (hi ⟨i',hi',hiB⟩)
    · exact hVuniq _ hw hWB

theorem cycle_matrix {m : M.Num} {Z : M.Str} (hinj : Injection M m Z) (up : Bool) :
    ∃ D : M.Str,M.le (M.length D) (M.mul m m)∧
      (∀ u,strict M u m→OneHot M m u D)∧
      ∀ u v,strict M u m→strict M v m→(row M m u v D↔cycleEdge M m Z up u v) := by
  obtain ⟨D,hLen,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B (cycleBit up) (fun _=>m)
    (fun _=>Z) (M.mul m m)
  have hEq : ∀ u v,strict M u m→strict M v m→(row M m u v D↔cycleEdge M m Z up u v) := by
    intro u v hu hv
    have hb : strict M (M.add (M.mul u m) v) (M.mul m m) := by
      apply strict_le_trans F B S _ _ _ (rect_inside_general F B S _ _ _ _ (le_refl F u) hv)
      exact mul_mono F B S _ _ _ (suc_le_of_strict F _ _ hu)
    unfold row
    rw [hBits _ hb,cycleBit_sem]
    constructor
    · rintro ⟨i,j,hi,hj,he,hE⟩
      obtain ⟨he1,he2⟩:=rect_unique_general F B S _ _ _ _ _ hv hj he
      simpa [←he1,←he2] using hE
    · intro he
      exact ⟨u,v,hu,hv,rfl,he⟩
  refine ⟨D,hLen,?_,hEq⟩
  intro u hu
  obtain ⟨v,hv,hE,hUniq⟩:=cycle_edge_total F B S hinj u hu up
  exact ⟨v,hv,(hEq _ _ hu hv).mpr hE,fun w hw hwB=>hUniq w hw ((hEq _ _ hu hw).mp hwB)⟩

def acceptBit : Formula := (atRow (free 1) zero (free 0) 0) 0

theorem cycle_accept {m : M.Num} {Z : M.Str} :
    ∃ A : M.Str,M.le (M.length A) m∧∀ r,strict M r m→(M.bit r A↔row M m M.zero r Z) := by
  obtain ⟨A,hA,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B acceptBit (fun _=>m) (fun _=>Z) m
  exact ⟨A,hA,fun r hr=>hBits r hr⟩

#print axioms cycleBit_sem
#print axioms cycleUp_total
#print axioms cycleDown_total
#print axioms cycle_total
#print axioms not_php_injection
#print axioms cycle_edge_total
#print axioms cycle_matrix
#print axioms cycle_accept
end
end PaperI.RelDFA
