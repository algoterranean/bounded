import PaperIPumpingPrefix1074

namespace ATG.PaperIPumpingRuleRows1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.PaperIPumpingTables1073 ATG.PaperIPumpingModelParse1073

def rows (M : Model) (J : M.Num) := suc M (M.add J J)

def Data (M : Model) (J r a b g : M.Num) : Prop :=
  (r=M.zero ∧ a=M.zero ∧ b=M.zero ∧ g=M.zero) ∨
  (r=M.one ∧ a=M.one ∧ b=M.zero ∧ g=M.zero) ∨
  (r=suc M b ∧ strict M M.zero b ∧ M.le b J ∧ a=M.zero ∧ g=M.one) ∨
  (r=M.add J (suc M b) ∧ strict M M.zero b ∧ strict M b J ∧ a=suc M b ∧ g=M.one)

def dataAt (J r a b g : E) : P :=
  or (conj [eq r (lit 0),eq a (lit 0),eq b (lit 0),eq g (lit 0)])
    (or (conj [eq r (lit 1),eq a (lit 1),eq b (lit 0),eq g (lit 0)])
      (or (conj [eq r (add b (lit 1)),lt (lit 0) b,le b J,eq a (lit 0),eq g (lit 1)])
        (conj [eq r (add J (add b (lit 1))),lt (lit 0) b,lt b J,eq a (add b (lit 1)),eq g (lit 1)])))

def dataFormula : Formula := dataAt (free 0) (free 1) (free 2) (free 3) (free 4) 0

theorem data_eval (M : Model) (HV : Satisfies M V0.Axiom) (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss dataFormula ↔ Data M (ns 0) (ns 1) (ns 2) (ns 3) (ns 4) := by
  let A:=basic_facts M HV ss
  simp only [dataFormula,dataAt,Data,conj,free,eq,add,lt,le,GrammarParseFormula.or,GrammarParseFormula.and,
    lit,Eval,numVal_eq,evalTerm,suc,strict,V0.lt,nv_one A HV ss,show nv M 0=M.zero from rfl,and_true,Nat.zero_add]

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem data_total (J r : M.Num) (hJ : M.le M.one J) (hr : strict M r (rows M J)) :
    ∃ a b g,Data M J r a b g := by
  by_cases hz : r=M.zero
  · exact ⟨M.zero,M.zero,M.zero,Or.inl ⟨hz,rfl,rfl,rfl⟩⟩
  by_cases h1 : r=M.one
  · exact ⟨M.one,M.zero,M.zero,Or.inr (Or.inl ⟨h1,rfl,rfl,rfl⟩)⟩
  obtain ⟨u,hu,he⟩ := A.B12 r hz
  have huPos : strict M M.zero u := ⟨A.B9 _,fun h=>h1 (by rw [←he,←h,suc,zero_add A HV ss])⟩
  by_cases hle : M.le u J
  · exact ⟨M.zero,u,M.one,Or.inr (Or.inr (Or.inl ⟨he.symm,huPos,hle,rfl,rfl⟩))⟩
  have hJu : M.le J u := (A.B10 J u).resolve_right hle
  obtain ⟨b,hb⟩ := (le_difference A HV ss J u).mp hJu
  have hbPos : strict M M.zero b := ⟨A.B9 _,fun h=>hle (by rw [←hb,←h,A.B3]; exact le_refl A _)⟩
  have hr2 : M.le r (M.add J J) := (A.B11 _ _).mpr hr
  have he' : r=M.add J (suc M b) := by rw [←he,←hb,A.B4]
  have hB : M.le (suc M b) J := by
    apply le_cancel_add_left A HV ss J
    exact he' ▸ hr2
  -- hbJ follows from suc b≤J, directly by strict-le.
  have hbJ' : strict M b J := strict_le_trans A HV ss _ _ _ ((A.B11 _ _).mp (le_refl A b)) hB
  exact ⟨suc M b,b,M.one,Or.inr (Or.inr (Or.inr ⟨he',hbPos,hbJ',rfl,rfl⟩))⟩

theorem data_bounds (J r a b g : M.Num) (hJ : M.le M.one J) (H : Data M J r a b g) :
    M.le a J ∧ M.le b J ∧ (g=M.zero∨g=M.one) := by
  rcases H with ⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩|⟨_,_,hb,rfl,rfl⟩|⟨_,_,hb,rfl,rfl⟩
  · exact ⟨A.B9 _,A.B9 _,Or.inl rfl⟩
  · exact ⟨hJ,A.B9 _,Or.inl rfl⟩
  · exact ⟨A.B9 _,hb,Or.inr rfl⟩
  · exact ⟨suc_le_of_strict A _ _ hb,hb.1,Or.inr rfl⟩

theorem data_terminal (J r a b g : M.Num) (H : Data M J r a b g) (hg : g=M.zero) :
    termRule M a M.zero ∧ b=M.zero := by
  have hne := (one_positive A HV ss).2
  rcases H with ⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩
  · exact ⟨⟨Or.inl rfl,rfl⟩,rfl⟩
  · exact ⟨⟨Or.inr rfl,rfl⟩,rfl⟩
  · exact False.elim (hne hg.symm)
  · exact False.elim (hne hg.symm)

theorem data_binary (J r a b g : M.Num) (H : Data M J r a b g) (hg : g=M.one) :
    binRule M J a b b := by
  have hne := (one_positive A HV ss).2
  rcases H with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,hb,hbJ,rfl,rfl⟩|⟨_,hb,hbJ,rfl,rfl⟩
  · exact False.elim (hne hg)
  · exact False.elim (hne hg)
  · exact ⟨rfl,Ne.symm hb.2,hbJ,Or.inl rfl⟩
  · exact ⟨rfl,Ne.symm hb.2,hbJ.1,Or.inr ⟨rfl,suc_le_of_strict A _ _ hbJ⟩⟩

theorem data_unique (J r a b g a' b' g' : M.Num) (hJ : M.le M.one J)
    (H : Data M J r a b g) (K : Data M J r a' b' g') :
    a=a'∧b=b'∧g=g' := by
  -- Row ranges are: 0, 1, [2,J+1], [J+2,2J].
  have hne := (one_positive A HV ss).2
  have hS (x : M.Num) (hx : strict M M.zero x) : strict M M.one (suc M x) := by
    have h := add_strict_left A HV ss M.zero x M.one hx
    rw [A.B3,add_comm A HV ss] at h
    exact h
  have hLast (x : M.Num) (hx : strict M M.zero x) :
      strict M (suc M J) (M.add J (suc M x)) := add_strict_left A HV ss _ _ _ (hS x hx)
  have hFirst (x : M.Num) (hx : M.le x J) : M.le (suc M x) (suc M J) := suc_le_suc A _ _ hx
  have hJ1 : M.le M.one (suc M J) := le_suc A _ _ hJ
  have h0 (x : M.Num) : strict M M.zero (suc M x) := ⟨A.B9 _,Ne.symm (A.B1 _)⟩
  rcases H with ⟨hR,rfl,rfl,rfl⟩|⟨hR,rfl,rfl,rfl⟩|⟨hR,hb,hbJ,rfl,rfl⟩|⟨hR,hb,hbJ,rfl,rfl⟩ <;>
    rcases K with ⟨hR',rfl,rfl,rfl⟩|⟨hR',rfl,rfl,rfl⟩|⟨hR',hb',hbJ',rfl,rfl⟩|⟨hR',hb',hbJ',rfl,rfl⟩
  all_goals try exact ⟨rfl,rfl,rfl⟩
  all_goals try exact False.elim (hne (hR.symm.trans hR'))
  all_goals try exact False.elim (hne (hR'.symm.trans hR))
  all_goals try exact False.elim ((h0 b').2 (hR.symm.trans hR'))
  all_goals try exact False.elim ((h0 b).2 (hR'.symm.trans hR))
  all_goals try exact False.elim ((hS b' hb').2 (hR.symm.trans hR'))
  all_goals try exact False.elim ((hS b hb).2 (hR'.symm.trans hR))
  all_goals try exact False.elim ((le_strict_trans A HV ss _ _ _ hJ1 (hLast b' hb')).2 (hR.symm.trans hR'))
  all_goals try exact False.elim ((le_strict_trans A HV ss _ _ _ hJ1 (hLast b hb)).2 (hR'.symm.trans hR))
  all_goals try exact False.elim ((le_strict_trans A HV ss _ _ _ (A.B9 _) (hLast b' hb')).2 (hR.symm.trans hR'))
  all_goals try exact False.elim ((le_strict_trans A HV ss _ _ _ (A.B9 _) (hLast b hb)).2 (hR'.symm.trans hR))
  all_goals try exact False.elim ((le_strict_trans A HV ss _ _ _ (hFirst b hbJ) (hLast b' hb')).2 (hR.symm.trans hR'))
  all_goals try exact False.elim ((le_strict_trans A HV ss _ _ _ (hFirst b' hbJ') (hLast b hb)).2 (hR'.symm.trans hR))
  all_goals try { have h := A.B2 b b' (hR.symm.trans hR'); subst b'; exact ⟨rfl,rfl,rfl⟩ }
  all_goals
    have h := A.B2 b b' (add_cancel_left A HV ss J _ _ (hR.symm.trans hR'))
    subst b'
    exact ⟨rfl,rfl,rfl⟩

#print axioms data_eval
#print axioms data_total
#print axioms data_bounds
#print axioms data_terminal
#print axioms data_binary
#print axioms data_unique
end ATG.PaperIPumpingRuleRows1074
