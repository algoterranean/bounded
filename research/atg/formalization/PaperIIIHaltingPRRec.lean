import PaperIIIHaltingPRBase

set_option maxHeartbeats 4000000
namespace ATG.PaperIIIHalting
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATGPaperIIIV0Arith ATGPaperIIIV0Mod ATGPaperIIIModEntail PaperI.NativeFormula
noncomputable section

def GSem (M:Model.{0,0}) (P:FullFormula) (s:SEnv M) (x y:M.Num) : Prop :=
  Holds M (push x (push y (fun _=>M.zero))) s P

theorem graphApp_sem (M:Model.{0,0}) (P:FullFormula) (n:NEnv M) (s:SEnv M) (x y:NTerm) :
    Holds M n s (GraphApp P x y) ↔ GSem M P s (evalTerm M n s x) (evalTerm M n s y) := by
  rw [GraphApp,holds_subst,GSem]
  have he : subNEnv M n s (fun i=>if i=0 then x else if i=1 then y else .zero)=
      push (evalTerm M n s x) (push (evalTerm M n s y) (fun _=>M.zero)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  rw [he]
  rfl

theorem gsem_true {f:Nat→Nat} {P:FullFormula} (H:Represents f P) (M:Model.{0,0})
    (HV:Satisfies M V0.Axiom) (s:SEnv M) (a:Nat) :
    GSem M P s (nv M a) (nv M (f a)) := H.1 M HV _ s a rfl rfl

theorem gsem_std {f:Nat→Nat} {P:FullFormula} (H:Represents f P)
    (s:SEnv stdCanonical) (a b:Nat) :
    GSem stdCanonical P s a b ↔ b=f a := H.2 _ s

def PSem (M:Model) (a b c:M.Num) : Prop :=
  (strict M a b ∧ c=M.add (M.mul b b) a) ∨
  (¬strict M a b ∧ c=M.add (M.add (M.mul a a) a) b)

theorem pair_sem (M:Model) (n:NEnv M) (s:SEnv M) (a b c:NTerm) :
    Holds M n s (PairFormula a b c) ↔ PSem M (evalTerm M n s a) (evalTerm M n s b) (evalTerm M n s c) :=
  Iff.rfl

theorem psem_true (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (s:SEnv M) (a b:Nat) :
    PSem M (nv M a) (nv M b) (nv M (Nat.pair a b)) := by
  exact (pair_sem M (push (nv M a) (push (nv M b) (fun _=>nv M (Nat.pair a b)))) s
    (.var 0) (.var 1) (.var 2)).mp
    (pair_true M HV _ s _ _ _ a b rfl rfl rfl)

theorem psem_std (a b c:Nat) : PSem stdCanonical a b c ↔ c=Nat.pair a b := by
  let n : NEnv stdCanonical:=push a (push b (fun _=>c))
  exact (pair_sem stdCanonical n (fun _=>⟨[],by simp [ATG.CanonicalStrings.Canon]⟩)
    (.var 0) (.var 1) (.var 2)).symm.trans (pair_std n _ _ _ _)

def NatMember : List Nat→Formula
  | []=>.falsum
  | a::L=>.or (.eq (.var 0) (natTerm a)) (NatMember L)

theorem NatMember_eval (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M)
    (L:List Nat) (a:Nat) (ha:n 0=nv M a) :
    Eval M n s (NatMember L) ↔ a∈L := by
  induction L with
  | nil=>simp [NatMember,Eval]
  | cons x L ih=>
    simp only [NatMember,Eval,evalTerm,evalNatTerm_generic,ha,ih,List.mem_cons]
    exact or_congr (numeral_eq (basic_facts M HV s) a x) Iff.rfl

theorem finite_bits (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M)
    (L:List Nat) (B:Nat) :
    ∃ X:M.Str,∀ a<B,M.bit (nv M a) X↔a∈L := by
  have H:=HV _ (V0.Axiom.compOf (natTerm B) (NatMember L)) n s
  obtain ⟨X,hX,hh⟩:=(V0.comp_semantics M (NatMember L) (natTerm B) n s).mp H
  refine ⟨X,fun a ha=>?_⟩
  have hlt:strict M (nv M a) (nv M B):=(numeral_lt (basic_facts M HV s) a B).mpr ha
  exact (hh (nv M a) (by simpa [evalNatTerm_generic] using hlt)).trans
    (NatMember_eval M HV _ s L a rfl)

def LeF (x y:NTerm) : FullFormula := .bounded (.le x y)
def LtF (x y:NTerm) : FullFormula := .bounded (V0.lt x y)
def RowF (i a B:NTerm) : FullFormula :=
  .bounded (.bit (.add (.mul i (.add B .one)) a) 0)
def RowSem (M:Model) (X:M.Str) (i a B:M.Num) : Prop :=
  M.bit (M.add (M.mul i (suc M B)) a) X

def RecStep (Q:FullFormula) : FullFormula :=
  .someN (.someN (.and (PairFormula (.var 4) (.var 3) (.var 1))
    (.and (PairFormula (.var 7) (.var 1) (.var 0))
      (GraphApp Q (.var 0) (.var 2)))))

def RecFormula (P Q:FullFormula) : FullFormula :=
  let e : FullFormula := .allN (.implies (LeF (.var 0) (.var 2))
    (.someN (.and (LeF (.var 0) (.var 2)) (RowF (.var 1) (.var 0) (.var 2)))))
  let base : FullFormula := .allN (.implies
    (.and (LeF (.var 0) (.var 1)) (RowF .zero (.var 0) (.var 1)))
    (GraphApp P (.var 3) (.var 0)))
  let pre : FullFormula := .and (LtF (.var 2) (.var 4))
    (.and (LeF (.var 1) (.var 3)) (.and (LeF (.var 0) (.var 3))
      (.and (RowF (.var 2) (.var 1) (.var 3))
        (RowF (.add (.var 2) .one) (.var 0) (.var 3)))))
  let step : FullFormula := .allN (.allN (.allN (.implies pre (RecStep Q))))
  let body : FullFormula := .and (PairFormula (.var 2) (.var 1) (.var 3))
    (.and (LeF (.var 4) (.var 0)) (.and (RowF (.var 1) (.var 4) (.var 0))
      (.and e (.and base step))))
  .someN (.someN (.someN (.someS body)))

theorem rec_sem (M:Model.{0,0}) (P Q:FullFormula) (n:NEnv M) (s:SEnv M) :
    Holds M n s (RecFormula P Q) ↔ ∃ z t B X,
      PSem M z t (n 0) ∧ M.le (n 1) B ∧ RowSem M X t (n 1) B ∧
      (∀ i,M.le i t→∃ a,M.le a B ∧ RowSem M X i a B) ∧
      (∀ a,M.le a B ∧ RowSem M X M.zero a B→GSem M P (push X s) z a) ∧
      (∀ i a b,strict M i t ∧ M.le a B ∧ M.le b B ∧
        RowSem M X i a B ∧ RowSem M X (suc M i) b B→
        ∃ c d,PSem M i a c ∧ PSem M z c d ∧ GSem M Q (push X s) d b) := by
  simp only [RecFormula,RecStep,Holds,LeF,LtF,RowF,pair_sem,graphApp_sem,Eval,evalTerm,push,
    V0.eval_lt,PSem,RowSem,suc,strict]

def recValue (f g:Nat→Nat) (z:Nat) (i:Nat) : Nat :=
  i.rec (f z) (fun y IH=>g (Nat.pair z (Nat.pair y IH)))

theorem table_index_injective {B i j a b:Nat} (ha:a≤B) (hb:b≤B)
    (h:i*(B+1)+a=j*(B+1)+b) : i=j ∧ a=b := by
  have hi:i=j:=by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · have hm: (i+1)*(B+1) ≤ j*(B+1):=Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · have hm: (j+1)*(B+1) ≤ i*(B+1):=Nat.mul_le_mul_right _ (by omega)
      nlinarith
  subst j
  exact ⟨rfl,by omega⟩

theorem table_bit (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M)
    (f g:Nat→Nat) (z t:Nat) :
    ∃ B:Nat,∃ X:M.Str,
      (∀ i≤t,recValue f g z i≤B) ∧
      ∀ i≤t,∀ a≤B,RowSem M X (nv M i) (nv M a) (nv M B) ↔ a=recValue f g z i := by
  let F:=basic_facts M HV s
  let B:=∑ i∈Finset.range (t+1),recValue f g z i
  have hB:∀ i≤t,recValue f g z i≤B:=by
    intro i hi
    exact Finset.single_le_sum (fun j hj=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  let L:=(List.range (t+1)).map (fun i=>i*(B+1)+recValue f g z i)
  obtain ⟨X,hX⟩:=finite_bits M HV n s L ((t+1)*(B+1))
  refine ⟨B,X,hB,?_⟩
  intro i hi a ha
  have hm:i*(B+1)+a<(t+1)*(B+1):=by
    have h: (i+1)*(B+1) ≤ (t+1)*(B+1):=Nat.mul_le_mul_right _ (by omega)
    nlinarith
  unfold RowSem
  change M.bit (M.add (M.mul (nv M i) (nv M (B+1))) (nv M a)) X ↔ _
  rw [nv_mul F,nv_add F,hX _ hm]
  constructor
  · intro h
    obtain ⟨j,hj,he⟩:=List.mem_map.mp h
    have hjt:j≤t:=by have h:=List.mem_range.mp hj;omega
    obtain ⟨hij,hv⟩:=table_index_injective (hB j hjt) ha he
    subst j
    exact hv.symm
  · intro h
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),by rw [h]⟩

end
end ATG.PaperIIIHalting

#print axioms ATG.PaperIIIHalting.graphApp_sem
#print axioms ATG.PaperIIIHalting.gsem_true
#print axioms ATG.PaperIIIHalting.gsem_std
#print axioms ATG.PaperIIIHalting.pair_sem
#print axioms ATG.PaperIIIHalting.psem_true
#print axioms ATG.PaperIIIHalting.psem_std
#print axioms ATG.PaperIIIHalting.NatMember_eval
#print axioms ATG.PaperIIIHalting.finite_bits
#print axioms ATG.PaperIIIHalting.rec_sem
#print axioms ATG.PaperIIIHalting.table_index_injective
#print axioms ATG.PaperIIIHalting.table_bit
