import PaperIVCopiedJacobian1087
import PaperIVLocal1078ThreeInput

/-! Relate every literal homogeneous local-row solution to the actual
affine copied-chain Jacobian. The row indexing uses the copy/main
equations in the opposite within-stage order; this is only a row swap. -/
namespace ATG.PaperIVPowerChain1087
open ATG.BilinearPath ATG.PaperIVLocal1078
open MvPolynomial
variable {K : Type*} [Field K]
set_option linter.unusedSimpArgs false

theorem copied_local_affine (n:Nat)(a:K)(ha:a≠0)
    (p:Factor n→Line K)(hp:∀ r,rowValue n a p r):
    (∀ r,(p r).v≠0) ∧
    Affine n 2 a (fun i=>(p (i,false)).u/(p (i,false)).v) ∧
    ∀ i,(p (i,true)).u/(p (i,true)).v=(p (i,false)).u/(p (i,false)).v :=by
  let x:Fin (n+1)→Line K:=fun i=>p (i,false)
  let y:Fin (n+1)→Line K:=fun i=>p (i,true)
  have hcopy (i:Fin (n+1)):copyRow (x i) (y i):=by
    simpa [rowValue,x,y] using hp (i,true)
  have hstep (i:Fin n):threeRow (x i.castSucc) (y i.castSucc) (x i.succ):=by
    have hi:i.castSucc.val<n:=i.isLt
    simpa [rowValue,hi,x,y,Fin.val_castSucc] using hp (i.castSucc,false)
  have hlast:lastRow (x (Fin.last n)) (y (Fin.last n)) a :=by
    simpa [rowValue,x,y] using hp (Fin.last n,false)
  have hbridge (i:Fin n):Bridge (squarePlane (x i.castSucc)) (x i.succ):=
    three_to_bridge _ _ _ (hcopy i.castSucc) (hstep i)
  have hterm:(squarePlane (x (Fin.last n))).w0=a*(squarePlane (x (Fin.last n))).w2:=
    three_to_last _ _ a (hcopy (Fin.last n)) hlast
  have xv (i:Fin (n+1)):(x i).v≠0:=by
    induction i using Fin.reverseInduction with
    | last => exact (terminal_chart _ _ (square_link _) a ha hterm).2
    | cast i ih => exact fun hz=>ih ((bridge_v_zero_iff _ _ _ (square_link _) (hbridge i)).mp hz)
  have yv (i:Fin (n+1)):(y i).v≠0 :=by
    obtain ⟨c,hc,hu,hv⟩:=ATG.PaperIVLocal1077.collinear_scale _ _ (hcopy i)
    rw [hv];exact mul_ne_zero hc (xv i)
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro r
    rcases r with ⟨i,b⟩
    cases b
    · exact xv i
    · exact yv i
  · intro i
    exact bridge_ratio _ _ _ (square_link _) (hbridge i) (xv i.castSucc)
  · exact terminal_ratio _ _ (square_link _) a ha hterm
  · intro i
    exact (div_eq_div_iff (yv i) (xv i)).mpr (by
      unfold copyRow at hcopy
      simpa [mul_comm] using (hcopy i).symm)

theorem copied_local_transverse (n:Nat)(a:K)(ha:a≠0)(h2:(2:K)≠0)
    (p:Factor n→Line K)(hp:∀ r,rowValue n a p r):
    (∀ r,(p r).v≠0) ∧
    ∃ z:Fin (n+1)→K,Affine n 2 a z ∧
      (∀ r,(p r).u/(p r).v=copiedPoint z r) ∧
      (∀ r,eval (copiedPoint z) (copiedRow n a r)=0) ∧
      Matrix.det (copiedJacobian n a z)≠0 :=by
  obtain ⟨hchart,hz,hcopy⟩:=copied_local_affine n a ha p hp
  let z:Fin (n+1)→K:=fun i=>(p (i,false)).u/(p (i,false)).v
  refine ⟨hchart,z,hz,?_,copied_row_eval n a z hz,copied_jacobian_det_nonzero n a z ha h2 hz⟩
  intro r
  rcases r with ⟨i,b⟩
  cases b
  · rfl
  · exact hcopy i

#print axioms copied_local_affine
#print axioms copied_local_transverse
end ATG.PaperIVPowerChain1087
