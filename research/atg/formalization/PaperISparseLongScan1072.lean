import PaperISparseCounterInit1072

/-! Complete physical long matching prefix of A_J, through the first
actual arrival at the right sentinel. The EOF classification phase is
separate. -/
namespace PaperI.SparseLongScan1072
open PaperI.Native PaperI.SparseCounterCode1072 PaperI.SparseCounterCarry1072 PaperI.SparseAmortization1072
open PaperI.SparseCounterInit1072 PaperI.NativeSATTape PaperI.NativeSATEnumeration
open ATG.PaperII.PCMCounter
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem all_zero_scan (s J n T:Nat)(hn:16≤n)(ht:n<T):
    let F:=List.replicate n false
    let m:=n-16
    let a:=counter initialDigits m
    let t:=28+elapsed initialDigits m
    iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) t=
      cfg T scanState (n+1) 1 (tapeWord T a) [] ∧ bitsValue a=n ∧ t≤4*n :=by
  dsimp only
  let F:=List.replicate n false
  let m:=n-16
  have hlen:F.length=n:=by simp [F]
  have hz:∀ i<n,F.getD i false=false:=by
    intro i hi
    simp [F,List.getD_eq_getElem?_getD,List.getElem?_replicate,hi]
  have hi:=initialized s J F T (by omega) (by omega) (fun i h=>hz i (by omega))
  have hs:=scan_many s J F T 16 m initialDigits (by dsimp [m];omega)
    (by change 5+(n-16)<T;omega) (fun i _ hi=>hz i (by dsimp [m] at hi;omega))
  change iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) (28+elapsed initialDigits m)=
    cfg T scanState (n+1) 1 (tapeWord T (counter initialDigits m)) []∧_
  refine ⟨?_,?_,?_⟩
  · rw [iter_add,hi,hs]
    have he:16+m+1=n+1:=by dsimp [m];omega
    rw [he]
  · rw [counter_value,initial_value];omega
  · have h:=elapsed_linear initialDigits m
    rw [initial_ones] at h
    dsimp [m] at h ⊢
    omega

#print axioms all_zero_scan
end
end PaperI.SparseLongScan1072
