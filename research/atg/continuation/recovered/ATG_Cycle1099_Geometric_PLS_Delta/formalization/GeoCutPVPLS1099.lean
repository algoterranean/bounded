import GeoCutPVMinTheory1099

/-! Explicit PLS normal-form successor, and reusable same-model witness
    transfer for the literal closed cut geometry sentence. -/
namespace ATG.GeoCutPVPLS1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.GeoSISPVSums1097
open ATG.GeoLOCBoundedMin1098 ATG.GeoCutPVVerify1099 ATG.GeoCutPVCost1099
open ATG.GeoCutPVNeighbor1099 ATG.GeoCutPVMinTheory1099 ATG.GeoCutPVSentence1099
noncomputable section
set_option maxHeartbeats 3000000

def newCandidate : Term 4:=.app nextCode Term.var
def oldCost : Term 4:=.app costCode Term.var
def newCost : Term 4:=.app costCode ![.var 0,.var 1,.var 2,newCandidate]
def strictNextCode : Code 4:=.compose (chooseT (leT (succ newCost) oldCost) newCandidate (.var 3))

theorem strictNext_exact (q n a s:Nat):evalCode strictNextCode ![q,n,a,s]=
    if score q n a (evalCode nextCode ![q,n,a,s])<score q n a s then evalCode nextCode ![q,n,a,s] else s:=by
  change evalTerm (chooseT (leT (succ newCost) oldCost) newCandidate (.var 3)) ![q,n,a,s]=_
  rw [chooseTerm_exact,leTerm_exact]
  have hn:evalTerm newCandidate ![q,n,a,s]=evalCode nextCode ![q,n,a,s]:=rfl
  have ho:evalTerm oldCost ![q,n,a,s]=score q n a s:=rfl
  have he:evalTerm newCost ![q,n,a,s]=score q n a (evalCode nextCode ![q,n,a,s]):=by
    change evalCode costCode (fun j=>evalTerm (![.var 0,.var 1,.var 2,newCandidate] j) ![q,n,a,s])=_
    rw [eval_vec4,hn]; rfl
  change (if (if evalTerm newCost ![q,n,a,s]+1≤evalTerm oldCost ![q,n,a,s] then 1 else 0)=0 then s else evalTerm newCandidate ![q,n,a,s])=_
  simp only [hn,ho,he]
  by_cases h:score q n a (evalCode nextCode ![q,n,a,s])<score q n a s <;> simp [show score q n a (evalCode nextCode ![q,n,a,s])+1≤score q n a s↔score q n a (evalCode nextCode ![q,n,a,s])<score q n a s by omega,h]

theorem strictNext_bound (q n a s:Nat)(hs:s≤2^a.size):evalCode strictNextCode ![q,n,a,s]≤2^a.size:=by
  rw [strictNext_exact]; split
  · exact nextCode_bound _ _ _ _ hs
  · exact hs

theorem strictNext_decrease (q n a s:Nat)(h:evalCode strictNextCode ![q,n,a,s]≠s):
    score q n a (evalCode strictNextCode ![q,n,a,s])<score q n a s:=by
  rw [strictNext_exact] at h ⊢
  by_cases hh:score q n a (evalCode nextCode ![q,n,a,s])<score q n a s <;> simp [hh] at h ⊢

theorem strictNext_fixed_accept (q n a s:Nat)(h:evalCode strictNextCode ![q,n,a,s]=s):
    evalCode cutVerifierCode ![q,n,a,evalCode liftCode ![q,n,a,s]]=1:=by
  apply liftCode_accept
  rw [strictNext_exact] at h
  by_contra! hh
  rw [if_pos hh] at h
  rw [h] at hh
  omega

/-- The literal geometric theorem admits the usual same-model search
    reduction whenever the represented decoder's correctness law holds. -/
theorem cutStatement_transfer (M:Structure)(hG:Holds M Fin.elim0 cutStatement)
    {n:Nat}(x:Env M n)(Q N A K:Term n)(D V:Code (n+1))
    (hRed:∀ w:M.Carrier,
      M.le w (value M (sh (.var 1) one) (extend w (extend (value M A x) (extend (value M N x) (extend (value M Q x) Fin.elim0)))))→
      M.func cutVerifierCode ![value M Q x,value M N x,value M A x,w]=
        value M one (extend w (extend (value M A x) (extend (value M N x) (extend (value M Q x) Fin.elim0))))→
      M.le (M.func D (extend w x)) (value M K x) ∧
        M.func V (extend (M.func D (extend w x)) x)=value M one x):
    Holds M x (rankTotal K V):=by
  obtain ⟨w,hw,hv⟩:=hG (value M Q x) (value M N x) (value M A x)
  have hvalue:M.func cutVerifierCode ![value M Q x,value M N x,value M A x,w]=
      value M one (extend w (extend (value M A x) (extend (value M N x) (extend (value M Q x) Fin.elim0)))):=by
    change value M (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) _=_ at hv
    have he:(fun i=>value M (![.var 3,.var 2,.var 1,.var 0] i)
      (extend w (extend (value M A x) (extend (value M N x) (extend (value M Q x) (Fin.elim0:Env M 0))))))=
      ![value M Q x,value M N x,value M A x,w]:=by funext i; fin_cases i <;> rfl
    change M.func cutVerifierCode _=_ at hv
    rwa [he] at hv
  obtain ⟨hb,haccept⟩:=hRed w hw hvalue
  exact (rankTotal_sem M x K V).mpr ⟨M.func D (extend w x),hb,haccept⟩

#print axioms strictNext_decrease
#print axioms strictNext_fixed_accept
#print axioms cutStatement_transfer
end
end ATG.GeoCutPVPLS1099
