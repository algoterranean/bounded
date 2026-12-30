import Std
/-! Exact signed metadata-collapse obstruction on the actual Boolean
term values identified in Synchronous1494; no numerical approximation. -/
namespace ATG.PaperII.Aggregate1494

def bit (a:Bool):Int:=if a then 1 else 0

def agg (f:Bool→Bool→Int):Int:=2*f false false-f false true-f true false+f true true

theorem constants : agg (fun _ _=>0)=0 ∧ agg (fun _ _=>1)=1:=by decide

theorem marginals : agg (fun a _=>bit a)=0 ∧ agg (fun _ b=>bit b)=0:=by decide

theorem joint_and : agg (fun a b=>bit (a&&b))=1:=by decide

theorem joint_eq : agg (fun a b=>bit (a==b))=3:=by decide

theorem selected_tag : agg (fun a _=>bit (!a))=1:=by decide

theorem selected_witness : agg (fun a b=>bit (if a then a else b)) = -1:=by decide

/-- No common old binary operation descends through this collapse. -/
theorem no_shared_and (g:Int→Int→Int) (h0:g 0 0=0)
    (ha:g (agg (fun a _=>bit a)) (agg (fun _ b=>bit b))=agg (fun a b=>bit (a&&b))):False:=by
  rw [marginals.1,marginals.2,joint_and,h0] at ha
  omega

/-- No common fresh Skolem projection descends: selected challenge tag
and fixed second tag collapse together, their actual replies do not. -/
theorem no_shared_skolem (g:Int→Int) (hsecond:g (agg (fun _ _=>1))=agg (fun _ b=>bit b))
    (hselected:g (agg (fun a _=>bit (!a)))=agg (fun a b=>bit (if a then a else b))):False:=by
  rw [constants.2,marginals.2] at hsecond
  rw [selected_tag,selected_witness,hsecond] at hselected
  omega

#print axioms no_shared_and
#print axioms no_shared_skolem
end ATG.PaperII.Aggregate1494
