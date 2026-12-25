import PaperIIIGraphMatchingCore
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def Ordered (M : Model) (m k : M.Num) (U : M.Str) : Prop :=
  M.le (M.length U) (M.mul k m)∧
  (∀ i,strict M i k→OneHot M m i U)∧
  ∀ i j u v,strict M i k→strict M j k→strict M i j→strict M u m→strict M v m→
    row M m i u U→ row M m j v U→strict M u v

def Member (M : Model) (m k u : M.Num) (U : M.Str) : Prop :=
  ∃ i,strict M i k∧row M m i u U

def OrderedIn (M : Model) (m k l : M.Num) (U W : M.Str) : Prop :=
  ∀ u,strict M u m→Member M m k u U→Member M m l u W

def ordPositionFormula : Formula :=
  (all (free 3) fun j=>imp (lt j (free 3)) (all (free 1) fun u=>imp (lt u (free 1))
    (imp (atRow (free 1) (free 0) u 0) (imp (atRow (free 1) j u 1) (le (free 0) j))))) 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

omit F B S in
theorem ord_position_sem (i m k l : M.Num) (U W : M.Str) :
    Eval M (push i (push m (pairEnv k l))) (pairEnv U W) ordPositionFormula↔
    ∀ j u,strict M j l→strict M u m→ row M m i u U→ row M m j u W→M.le i j := by
  simp only [ordPositionFormula,all,imp,lt,le,atRow,addr,bit,free,Eval,evalTerm,push,pairEnv,
    if_true,if_false,Nat.one_ne_zero,row,strict,add,mul]
  constructor
  · intro H j u hj hu;exact H j hj.1 hj u hu.1 hu
  · intro H j _ hj u _ hu;exact H j u hj hu

theorem ordered_position {m k l : M.Num} {U W : M.Str}
    (hU:Ordered M m k U) (hW:Ordered M m l W) (hIn:OrderedIn M m k l U W)
    (i : M.Num) (hi:strict M i k) :
    ∀ j u,strict M j l→strict M u m→ row M m i u U→ row M m j u W→M.le i j := by
  apply (ord_position_sem i m k l U W).mp
  apply bounded_induction F B ordPositionFormula (push m (pairEnv k l)) (pairEnv U W) i
  · exact (ord_position_sem _ _ _ _ _ _).mpr (fun _ _ _ _ _ _=>F.B9 _)
  · intro t ht hIH
    apply (ord_position_sem _ _ _ _ _ _).mpr
    intro j u hj hu hR hS
    have htK:=strict_le_trans F B S _ _ _ ht hi.1
    have hNext:=le_strict_trans F B S _ _ _ (suc_le_of_strict F _ _ ht) hi
    obtain ⟨v,hv,hV,_⟩:=hU.2.1 t htK
    have htNext : strict M t (suc M t):=⟨F.B8 _ _,neq_suc_self F _⟩
    have hlt:=hU.2.2 t (suc M t) v u htK hNext htNext hv hu hV hR
    obtain ⟨z,hz,hZ⟩:=hIn v hv ⟨t,htK,hV⟩
    have htz: M.le t z := (ord_position_sem _ _ _ _ _ _).mp hIH z v hz hv hV hZ
    have hzj:strict M z j := by
      refine ⟨?_,?_⟩
      · rcases F.B10 z j with h|h
        · exact h
        · by_contra hh
          have he: z≠j:=fun he=>hh (he ▸ le_refl F _)
          have hbad:=hW.2.2 j z u v hj hz ⟨h,Ne.symm he⟩ hu hv hS hZ
          exact hlt.2 (F.B7 _ _ hlt.1 hbad.1)
      · intro he
        subst z
        exact hlt.2 (oneHot_equal (hW.2.1 _ hj) hv hu hZ hS)
    exact le_trans F B S _ _ _ (suc_le_suc F _ _ htz) (suc_le_of_strict F _ _ hzj)

theorem ordered_in_length {m k l : M.Num} {U W : M.Str}
    (hU:Ordered M m k U) (hW:Ordered M m l W) (hIn:OrderedIn M m k l U W) :
    M.le k l := by
  by_cases hk:k=M.zero
  · rw [hk];exact F.B9 _
  obtain ⟨i,hi,he⟩:=F.B12 k hk
  have hi':strict M i k :=⟨hi,fun h=>neq_suc_self F i (h.trans he.symm)⟩
  obtain ⟨u,hu,hR,_⟩:=hU.2.1 i hi'
  obtain ⟨j,hj,hS⟩:=hIn u hu ⟨i,hi',hR⟩
  have hij:=ordered_position F B S hU hW hIn i hi' j u hj hu hR hS
  rw [←he]
  exact le_trans F B S _ _ _ (suc_le_suc F _ _ hij) (suc_le_of_strict F _ _ hj)

#print axioms ord_position_sem
#print axioms ordered_position
#print axioms ordered_in_length
end
end PaperIII.GraphCert
