import PaperIMFVWalkStepFormula

/-! Entire logarithmic path metadata represented as two bounded numeric
witnesses. A bounded universal checks each actual three-level block. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def walkStepAt (q : Nat) (C v i L K : E) : P := fun d=>
  subBound (fun n=>if n=0 then C d else if n=1 then v d else if n=2 then i d else if n=3 then L d else K d) id (walkStepBody q)

theorem walkStepAt_exact (q : Nat) (hq:0<q) (C v i L K : E) (d : Nat)
    (n : NEnv listModel) (s : SEnv listModel)
    (h3:2^(3*(show Nat from evalTerm listModel n s (i d))+1)≤(show Nat from evalTerm listModel n s (C d)))
    (h2:2^(2*((show Nat from evalTerm listModel n s (i d))+1))≤(show Nat from evalTerm listModel n s (C d))) :
    Eval listModel n s (walkStepAt q C v i L K d)↔
      WalkStep q (evalTerm listModel n s (v d)) (evalTerm listModel n s (i d)) (evalTerm listModel n s (L d)) (evalTerm listModel n s (K d)) := by
  unfold walkStepAt
  rw [eval_subBound]
  have hn:subNEnv listModel n s (fun j=>if j=0 then C d else if j=1 then v d else if j=2 then i d else if j=3 then L d else K d)=
      walkStepEnv (evalTerm listModel n s (C d)) (evalTerm listModel n s (v d)) (evalTerm listModel n s (i d)) (evalTerm listModel n s (L d)) (evalTerm listModel n s (K d)) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> by_cases h3:j=3 <;> simp [walkStepEnv,subNEnv,h0,h1,h2,h3]
  rw [hn]
  exact walkStepBody_exact q _ _ _ _ _ hq s h3 h2

def walkBody (q : Nat) : Formula :=
  let C:=free 0
  let v:=free 1
  let h:=free 2
  let N:=free 3
  let k:=free 4
  let L:=free 5
  let K:=free 6
  (NativeFormula.and (lt L N) (NativeFormula.and (lt K (mul (numeral 4) (mul N N)))
    (NativeFormula.and (digitAt 4 C K (mul (numeral 2) h) k)
      (NativeFormula.all h fun i=>NativeFormula.imp (lt i h) (walkStepAt q C v i L K))))) 0

def walkEnv (C v h N k L K : Nat) : NEnv listModel :=
  fun n=>if n=0 then C else if n=1 then v else if n=2 then h else if n=3 then N else if n=4 then k else if n=5 then L else K

theorem walkBody_exact (q C v h k L K : Nat) (hq:0<q) (hk:k<q) (s : SEnv listModel)
    (hC:2^(3*h)≤C) :
    Eval listModel (walkEnv C v h (2^h) k L K) s (walkBody q)↔WalkMetadata q v h k L K := by
  have hpow:2^(2*h)≤C := (Nat.pow_le_pow_right (by decide) (by omega : 2*h≤3*h)).trans hC
  simp only [walkBody,NativeFormula.and,NativeFormula.all,NativeFormula.imp,lt,free,mul,numeral,
    Eval,evalTerm,push,listModel,walkEnv,eval_natTerm_expanded,eq,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,
    show (3:Nat)≠2 by decide,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,
    show (4:Nat)≠3 by decide,show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,
    show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide,show (6:Nat)≠0 by decide,show (6:Nat)≠1 by decide,
    show (6:Nat)≠2 by decide,show (6:Nat)≠3 by decide,show (6:Nat)≠4 by decide,show (6:Nat)≠5 by decide]
  constructor
  · rintro ⟨⟨hL,hLn⟩,⟨hK,hKn⟩,ht,hs⟩
    change L≤2^h at hL
    change L≠2^h at hLn
    change K≤4*(2^h*2^h) at hK
    change K≠4*(2^h*2^h) at hKn
    have ht':k=K/2^(2*h)%4 := ((digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mp ht).2
    refine ⟨by omega,by rw [pow_two];omega,ht'.symm,?_⟩
    intro i hi
    have h3:2^(3*i+1)≤C := (Nat.pow_le_pow_right (by decide) (by omega : 3*i+1≤3*h)).trans hC
    have h2:2^(2*(i+1))≤C := (Nat.pow_le_pow_right (by decide) (by omega : 2*(i+1)≤3*h)).trans hC
    have he0:=walkStepAt_exact q hq (free 0) (free 1) (fun e=>.var (e-1)) (free 5) (free 6) 1 (push i (walkEnv C v h (2^h) k L K)) s h3 h2
    have he:WalkStep q v i L K := he0.mp (hs i hi.le ⟨hi.le,hi.ne⟩)
    exact ⟨he.1,he.2.1,he.2.2.2.2⟩
  · intro hm
    have hK:K<4*(2^h*2^h) := by simpa [pow_two] using hm.2.1
    refine ⟨⟨hm.1.le,hm.1.ne⟩,⟨hK.le,hK.ne⟩,?_,?_⟩
    · exact (digitAt_standard 4 (by decide) _ _ _ _ _ _ _).mpr ⟨hpow,hm.2.2.1.symm⟩
    · intro i hi hlt
      have hi':i<h := by
        have ht:i≤h := hlt.1
        have hn:i≠h := hlt.2
        omega
      have h3:2^(3*i+1)≤C := (Nat.pow_le_pow_right (by decide) (by omega : 3*i+1≤3*h)).trans hC
      have h2:2^(2*(i+1))≤C := (Nat.pow_le_pow_right (by decide) (by omega : 2*(i+1)≤3*h)).trans hC
      have he0:=walkStepAt_exact q hq (free 0) (free 1) (fun e=>.var (e-1)) (free 5) (free 6) 1 (push i (walkEnv C v h (2^h) k L K)) s h3 h2
      apply he0.mpr
      change WalkStep q v i L K
      have hW:legalWalk q v h := fun j hj=>(hm.2.2.2 j hj).1
      have hx:=WalkMetadata_state _ _ _ _ _ _ hm i (by omega)
      have hy:=WalkMetadata_state _ _ _ _ _ _ hm (i+1) (by omega)
      refine ⟨(hm.2.2.2 i hi').1,(hm.2.2.2 i hi').2.1,?_,?_,(hm.2.2.2 i hi').2.2⟩
      · rw [hx];exact walkState_bound q v h k hq hk hW i (by omega)
      · rw [hy];exact walkState_bound q v h k hq hk hW (i+1) (by omega)

def walkAt (q : Nat) (C v h N k L K : E) : P := fun d=>
  subBound (fun n=>if n=0 then C d else if n=1 then v d else if n=2 then h d else if n=3 then N d else if n=4 then k d else if n=5 then L d else K d) id (walkBody q)

theorem walkAt_exact (q : Nat) (hq:0<q) (C v h N k L K : E) (d : Nat)
    (n : NEnv listModel) (s : SEnv listModel)
    (hN:(show Nat from evalTerm listModel n s (N d))=2^(show Nat from evalTerm listModel n s (h d)))
    (hk:(show Nat from evalTerm listModel n s (k d))<q)
    (hC:2^(3*(show Nat from evalTerm listModel n s (h d)))≤(show Nat from evalTerm listModel n s (C d))) :
    Eval listModel n s (walkAt q C v h N k L K d)↔
      WalkMetadata q (evalTerm listModel n s (v d)) (evalTerm listModel n s (h d)) (evalTerm listModel n s (k d))
        (evalTerm listModel n s (L d)) (evalTerm listModel n s (K d)) := by
  unfold walkAt
  rw [eval_subBound]
  have hn:subNEnv listModel n s (fun j=>if j=0 then C d else if j=1 then v d else if j=2 then h d else if j=3 then N d else if j=4 then k d else if j=5 then L d else K d)=
    walkEnv (evalTerm listModel n s (C d)) (evalTerm listModel n s (v d)) (evalTerm listModel n s (h d))
      (evalTerm listModel n s (N d)) (evalTerm listModel n s (k d)) (evalTerm listModel n s (L d)) (evalTerm listModel n s (K d)) := by
    funext j
    by_cases h0:j=0 <;> by_cases h1:j=1 <;> by_cases h2:j=2 <;> by_cases h3:j=3 <;> by_cases h4:j=4 <;> by_cases h5:j=5 <;>
      simp [walkEnv,subNEnv,h0,h1,h2,h3,h4,h5]
  rw [hn]
  have hEnv:=congrArg (fun x:Nat=>walkEnv (evalTerm listModel n s (C d)) (evalTerm listModel n s (v d))
    (evalTerm listModel n s (h d)) x (evalTerm listModel n s (k d)) (evalTerm listModel n s (L d)) (evalTerm listModel n s (K d))) hN
  dsimp only at hEnv
  rw [hEnv]
  exact walkBody_exact q _ _ _ _ _ _ hq hk s hC

#print axioms walkStepAt_exact
#print axioms walkBody_exact
#print axioms walkAt_exact
end
end PaperI.MFV
