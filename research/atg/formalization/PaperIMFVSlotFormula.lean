import PaperIMFVResidueFormula

/-! Literal host slot root value, including the actual constant-one
slot and zero padding. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
noncomputable section
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def slotRootBody (q : Nat) : Formula :=
  let C:=free 0
  let t:=free 1
  let h:=free 2
  let s:=free 3
  (NativeFormula.or (eq s (mul (succ t) (numeral q)))
    (NativeFormula.and (lt s (mul (succ t) (numeral q)))
      (existsN t fun j=>existsN (numeral q) fun k=>NativeFormula.and (lt k (numeral q))
        (NativeFormula.and (eq s (add (mul j (numeral q)) k)) (intervalAt q C j h zero k))))) 0

def slotEnv (C t h s : Nat) : NEnv listModel :=
  fun i=>if i=0 then C else if i=1 then t else if i=2 then h else s

theorem slotRootBody_exact (q C t h v : Nat) (hq:0<q) (hp:2^h≤C)
    (s : SEnv listModel) :
    Eval listModel (slotEnv C t h v) s (slotRootBody q)↔slotRead q (s 0) t h v []=true := by
  simp only [slotRootBody,NativeFormula.and,NativeFormula.or,existsN,lt,eq,free,add,mul,succ,one,zero,numeral,Eval,evalTerm,push,listModel,
    slotEnv,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide]
  unfold slotRead
  by_cases hv:v<(t+1)*q
  · rw [if_pos hv]
    have hnf:v≠(t+1)*q := by omega
    have hR:residueRead q (s 0) (v/q) h 0 (v%q) []=intervalLookup q (s 0) (v/q) h 0 (v%q) := by cases h <;> rfl
    rw [hR]
    constructor
    · rintro (H|⟨_,j,hj,k,hk,⟨hk1,hk2⟩,he,hL⟩)
      · exact (hnf H).elim
      · change k≤q at hk1
        change k≠q at hk2
        have hk':k<q := by omega
        change v=j*q+k at he
        have hJ:v/q=j := by rw [he,Nat.mul_comm j q,Nat.mul_add_div hq,Nat.div_eq_of_lt hk',Nat.add_zero]
        have hK:v%q=k := by rw [he,Nat.mul_comm j q,Nat.mul_add_mod,Nat.mod_eq_of_lt hk']
        rw [hJ,hK]
        refine (intervalAt_exact q hq _ _ _ _ _ _ _ _ ?_ ?_).mp hL <;> assumption
    · intro H
      let j:=v/q
      let k:=v%q
      have hj:j≤t := by have hh:j<t+1:=(Nat.div_lt_iff_lt_mul hq).mpr hv;omega
      have hk:k<q := Nat.mod_lt _ hq
      have he:v=j*q+k := by have hh:=Nat.mod_add_div v q;change k+q*j=v at hh;rw [Nat.mul_comm] at hh;omega
      refine Or.inr ⟨⟨hv.le,hv.ne⟩,j,hj,k,hk.le,⟨hk.le,hk.ne⟩,he,?_⟩
      refine (intervalAt_exact q hq _ _ _ _ _ _ _ _ ?_ ?_).mpr H <;> assumption
  · rw [if_neg hv]
    simp only [List.length_nil,Nat.zero_le,if_true,decide_eq_true_eq]
    constructor
    · rintro (H|⟨⟨h1,h2⟩,_⟩)
      · exact H
      · change v≤(t+1)*q at h1
        change v≠(t+1)*q at h2
        omega
    · exact Or.inl

def slotAt (q : Nat) (C t h v : E) : P := fun d=>
  subBound (fun i=>if i=0 then C d else if i=1 then t d else if i=2 then h d else v d) id (slotRootBody q)

theorem slotAt_exact (q : Nat) (hq:0<q) (C t h v : E) (d : Nat)
    (n : NEnv listModel) (s : SEnv listModel)
    (hp:2^(show Nat from evalTerm listModel n s (h d))≤(show Nat from evalTerm listModel n s (C d))) :
    Eval listModel n s (slotAt q C t h v d)↔
      slotRead q (s 0) (evalTerm listModel n s (t d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (v d)) []=true := by
  unfold slotAt
  rw [eval_subBound]
  have hn:subNEnv listModel n s (fun i=>if i=0 then C d else if i=1 then t d else if i=2 then h d else v d)=
    slotEnv (evalTerm listModel n s (C d)) (evalTerm listModel n s (t d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (v d)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> simp [slotEnv,subNEnv,h0,h1,h2]
  rw [hn]
  exact slotRootBody_exact q _ _ _ _ hq hp s

def residueNodeAt (q : Nat) (C v D j h k : E) : P := fun d=>
  subBound (fun i=>if i=0 then C d else if i=1 then v d else if i=2 then D d else if i=3 then j d else if i=4 then h d else k d) id (residueNodeBody q)

theorem residueNodeAt_exact (q : Nat) (hq:q=2∨q=3) (C v D j h k : E) (d : Nat)
    (n : NEnv listModel) (s : SEnv listModel)
    (hk:(show Nat from evalTerm listModel n s (k d))<q)
    (hD:(show Nat from evalTerm listModel n s (D d))≤3*(show Nat from evalTerm listModel n s (h d)))
    (hC:2^(3*(show Nat from evalTerm listModel n s (h d)))≤(show Nat from evalTerm listModel n s (C d)))
    (hC':4≤(show Nat from evalTerm listModel n s (C d))) :
    Eval listModel n s (residueNodeAt q C v D j h k d)↔
      residueNumericRead q (s 0) (evalTerm listModel n s (j d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (k d)) (evalTerm listModel n s (v d)) (evalTerm listModel n s (D d))=true := by
  unfold residueNodeAt
  rw [eval_subBound]
  have hn:subNEnv listModel n s (fun i=>if i=0 then C d else if i=1 then v d else if i=2 then D d else if i=3 then j d else if i=4 then h d else k d)=
    residueNodeEnv (evalTerm listModel n s (C d)) (evalTerm listModel n s (v d)) (evalTerm listModel n s (D d)) (evalTerm listModel n s (j d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (k d)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> by_cases h3:i=3 <;> by_cases h4:i=4 <;> simp [residueNodeEnv,subNEnv,h0,h1,h2,h3,h4]
  rw [hn]
  exact residueNodeBody_exact q _ _ _ _ _ _ hq hk hD hC hC' s

#print axioms slotRootBody_exact
#print axioms slotAt_exact
#print axioms residueNodeAt_exact
end
end PaperI.MFV
