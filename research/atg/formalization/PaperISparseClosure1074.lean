import PaperISparseSyntax1074

namespace PaperI.SparseClosure1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open PaperI.SparseSyntax1074
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def bindN (M:Model)(q b r w n t u c:M.Num)(ν:NEnv M):NEnv M:=
  push q (push b (push r (push w (push n (push t (push u (push c ν)))))))
def bindS (M:Model)(E Z F R W:M.Str)(σ:SEnv M):SEnv M:=
  push W (push Z (push F (push E (push R σ))))

theorem bindN_eq (M:Model)(q b r w n t u c:M.Num)(ν:NEnv M)(σ:SEnv M):
    subNEnv M (bindN M q b r w n t u c ν) σ outerN=nEnv M q b r w n t u c:=by
  funext j
  by_cases hj:j<7
  · interval_cases j <;>rfl
  · have he:min j 7=7:=Nat.min_eq_right (by omega)
    simp [subNEnv,outerN,he,bindN,evalTerm,push,nEnv,
      show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega]

theorem bindS_eq (M:Model)(E Z F R W:M.Str)(σ:SEnv M):
    subSEnv M (bindS M E Z F R W σ) outerS=sEnv M E Z F R W:=by
  funext j
  by_cases hj:j<4
  · interval_cases j <;>rfl
  · have he:min j 4=4:=Nat.min_eq_right (by omega)
    simp [subSEnv,outerS,he,bindS,push,sEnv,Function.comp_def,
      show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega]

theorem failure_bind (M:Model)(s a:Nat)(E F R:M.Str)(c:M.Num)(ν:NEnv M)(σ:SEnv M):
    (∃ Z W:M.Str,∃ u t n w r b q:M.Num,
      Eval M (bindN M q b r w n t u c ν) (bindS M E Z F R W σ) (subBound outerN outerS (failMatrix s a)))↔
      Failure M s a E F R c:=by
  simp only [eval_subBound,bindN_eq,bindS_eq,fail_eval]
  constructor
  · rintro ⟨Z,W,u,t,n,w,r,b,q,⟨rfl,rfl⟩,h⟩
    exact ⟨q,b,r,w,n,Z,W,h⟩
  · rintro ⟨q,b,r,w,n,Z,W,h⟩
    exact ⟨Z,W,rclk M n a,clk M n c s,n,w,r,b,q,⟨rfl,rfl⟩,h⟩

theorem success_bind (M:Model)(s a:Nat)(E F R:M.Str)(c:M.Num)(ν:NEnv M)(σ:SEnv M):
    (∃ Z W:M.Str,∃ u t n w r b q:M.Num,
      Eval M (bindN M q b r w n t u c ν) (bindS M E Z F R W σ) (subBound outerN outerS (totalMatrix s a)))↔
      Success M s a E F R c:=by
  simp only [eval_subBound,bindN_eq,bindS_eq,total_eval]
  constructor
  · rintro ⟨Z,W,u,t,n,w,r,b,q,⟨rfl,rfl⟩,h⟩
    exact ⟨q,b,r,w,n,Z,W,h⟩
  · rintro ⟨q,b,r,w,n,Z,W,h⟩
    exact ⟨Z,W,rclk M n a,clk M n c s,n,w,r,b,q,⟨rfl,rfl⟩,h⟩

theorem guard_eval (M:Model)(ν:NEnv M)(σ:SEnv M):
    Eval M ν σ markedGuard↔Guard M (σ 0):=by rfl

theorem H_sem (M:Model)(s a:Nat)(R:Bits)(ν:NEnv M)(σ:SEnv M):
    Holds M ν σ (H s a R)↔
      ∃ ref:M.Str,Lit M ref R∧∀ E:M.Str,∀ c:M.Num,c≠M.zero→∃ F:M.Str,Failure M s a E F ref c:=by
  change (∃ ref:M.Str,Eval M ν (push ref σ) (literalWord R)∧
    ∀ E:M.Str,∀ c:M.Num,c≠M.zero→∃ F:M.Str,∃ Z W:M.Str,∃ u t n w r b q:M.Num,
      Eval M (bindN M q b r w n t u c ν) (bindS M E Z F ref W σ) (subBound outerN outerS (failMatrix s a)))↔_
  simp only [failure_bind]
  constructor <;>rintro ⟨ref,hR,h⟩
  · exact ⟨ref,(lit_env M R ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl).mp hR,h⟩
  · exact ⟨ref,(lit_env M R ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl).mpr hR,h⟩

theorem T_sem (M:Model)(s a:Nat)(R:Bits)(ν:NEnv M)(σ:SEnv M):
    Holds M ν σ (T s a R)↔
      ∃ ref:M.Str,Lit M ref R∧∃ E:M.Str,∃ c:M.Num,c≠M.zero∧∀ F:M.Str,Guard M F→Success M s a E F ref c:=by
  change (∃ ref:M.Str,Eval M ν (push ref σ) (literalWord R)∧
    ∃ E:M.Str,∃ c:M.Num,c≠M.zero∧∀ F:M.Str, Eval M (push c ν) (push F (push E (push ref σ))) markedGuard→
      ∃ Z W:M.Str,∃ u t n w r b q:M.Num,
      Eval M (bindN M q b r w n t u c ν) (bindS M E Z F ref W σ) (subBound outerN outerS (totalMatrix s a)))↔_
  simp only [success_bind,guard_eval,push]
  constructor <;>rintro ⟨ref,hR,h⟩
  · exact ⟨ref,(lit_env M R ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl).mp hR,h⟩
  · exact ⟨ref,(lit_env M R ν (fun _=>M.zero) (push ref σ) (fun _=>ref) rfl).mpr hR,h⟩

#print axioms bindN_eq
#print axioms bindS_eq
#print axioms failure_bind
#print axioms success_bind
#print axioms guard_eval
#print axioms H_sem
#print axioms T_sem
end
end PaperI.SparseClosure1074
