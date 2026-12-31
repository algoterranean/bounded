import BareArithmetic3630
import SelectBase3638
namespace G3646
open G3510 G3630 G3638
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 4000000

-- Actual length induction from notation PIND on a physically supplied
-- carrier. This is NOT ordinary successor induction on arbitrary numbers.
def head3646 {n:Nat}(t:Term (n+1)):Sub (n+1) (n+1):=
  Fin.cases t (fun j=>.var j.succ)
def At3646 {n:Nat}(p:OpenFormula (n+1))(t:Term (n+1)):Form (n+1):=
  embedOpen (openSub (head3646 t) p)
def LenOpen3646 {n:Nat}(p:OpenFormula (n+1)):OpenFormula (n+1):=
  openSub (head3646 (len (.var 0))) p
def pTemplate3646 {n:Nat}(p:OpenFormula (n+1)):Form (n+2):=
  embedOpen (openSub (Fin.cases (.var 0) (fun j=>.var j.succ.succ)) p)

theorem template_inst3646 {n:Nat}(p:OpenFormula (n+1))(t:Term (n+1)):
    instanceOf (pTemplate3646 p) t=At3646 p t:=by
  unfold instanceOf pTemplate3646 At3646
  rw [open_embed_sub3622,open_comp3622]
  congr 2;funext j;cases j using Fin.cases <;> rfl

theorem atReplace3646 {n:Nat}{Γ:List (Form (n+1))}(p:OpenFormula (n+1)){a b:Term (n+1)}
    (he:Derives Γ (.eq a b))(hp:Derives Γ (At3646 p a)):Derives Γ (At3646 p b):=by
  rw [←template_inst3646] at hp ⊢
  exact Derives.eqReplace (pTemplate3646 p) a b he hp

theorem head_comp3646 {n:Nat}(a b:Term (n+1)):
    subComp3622 (head3646 a) (head3646 b)=head3646 (substTerm (head3646 b) a):=by
  funext j;cases j using Fin.cases <;> rfl

theorem lengthStepEq3646 {n:Nat}(t:Term n):
    Derives [] (.imp (.not (.eq t z)) (.eq (len t) (succ (len (ms t one))))) :=by
  have h:=base_inst3630 (.imp (.not (.eq x z)) (.eq (len x) (succ (len (ms x one))))) (by simp [basic12]) (![t,t]:Sub 2 n)
  have hl (s:Sub 2 n)(r:Term 2):substTerm s (len r)=len (substTerm s r):=rfl
  simpa only [openSub,embedOpen,sub_zero3622,subOne,subMs,subSucc,hl,substTerm,x] using h

theorem pindBase_len3646 {n:Nat}(p:OpenFormula (n+1)):
    pindBase (LenOpen3646 p)=instanceOf (embedOpen p) (len z):=by
  unfold pindBase LenOpen3646 instanceOf
  rw [open_embed_sub3622,open_comp3622,open_embed_sub3622]
  congr 2;funext j;cases j using Fin.cases
  · change substTerm (plug (z:Term n)) (len (.var 0))=len z; rfl
  · rfl

theorem pindParent_len3646 {n:Nat}(p:OpenFormula (n+1)):
    pindParent (LenOpen3646 p)=At3646 p (len (ms (.var 0) one)):=by
  unfold pindParent LenOpen3646 At3646
  rw [open_embed_sub3622,open_comp3622]
  congr 2;funext j;cases j using Fin.cases <;> rfl

theorem liftedBase3646 {n:Nat}(p:OpenFormula (n+1))(h:Derives [] (instanceOf (embedOpen p) z)):
    Derives [] (At3646 p z):=by
  have hh:=Derives.sub (shiftSub n) h
  change Derives [] (subst (shiftSub n) (subst (plug z) (embedOpen p))) at hh
  rw [open_embed_sub3622,open_embed_sub3622,open_comp3622] at hh
  have hm:subComp3622 (plug (z:Term n)) (shiftSub n)=head3646 z:=by
    funext j;cases j using Fin.cases
    · exact sub_zero3622 _
    · rfl
  rw [hm] at hh
  exact hh

theorem lengthInd3646 {n:Nat}(p:OpenFormula (n+1))
    (hbase:Derives [] (instanceOf (embedOpen p) z))
    (hstep:Derives [] (.imp (At3646 p (len (.var 0))) (At3646 p (succ (len (.var 0)))))):
    Derives [] (.all (embedOpen (LenOpen3646 p))) :=by
  have hb:Derives [] (pindBase (LenOpen3646 p)):=by
    rw [pindBase_len3646]
    exact Derives.eqReplace (embedOpen p) z (len z) (eqSym (len_zero3638 n)) hbase
  have hs:Derives [] (.all (.imp (pindParent (LenOpen3646 p)) (embedOpen (LenOpen3646 p)))):=by
    apply Derives.allI
    rw [pindParent_len3646]
    change Derives [] (.imp (At3646 p (len (ms (.var 0) one))) (At3646 p (len (.var 0))))
    apply Derives.impI
    let t:Term (n+1):=.var 0
    let a:=len (ms t one)
    let K:=At3646 p a
    have hK:Derives [K] K:=Derives.hyp (by simp)
    apply Derives.orE (bareWeak (em3630 (.eq t z)))
    · let Γ:List (Form (n+1)):=[.eq t z,K]
      have he:Derives Γ (.eq t z):=Derives.hyp (by simp [Γ])
      have hl:=eqTrans (unary_congr .len he) (bareWeak (len_zero3638 (n+1)))
      exact atReplace3646 p (eqSym hl) (bareWeak (liftedBase3646 p hbase))
    · let Γ:List (Form (n+1)):=[.not (.eq t z),K]
      have hn:Derives Γ (.not (.eq t z)):=Derives.hyp (by simp [Γ])
      have hl:=Derives.impE (bareWeak (lengthStepEq3646 t)) hn
      have hsub:=Derives.sub (head3646 (ms t one)) hstep
      simp only [List.map_nil,subst,open_embed_sub3622,At3646,open_comp3622,head_comp3646] at hsub
      have hrec:Derives [] (.imp (At3646 p a) (At3646 p (succ a))) :=by
        exact hsub
      have hpa:Derives Γ (At3646 p (succ a)):=Derives.impE (bareWeak hrec) (weakCons _ hK)
      exact atReplace3646 p (eqSym hl) hpa
  exact Derives.impE (Derives.impE (Derives.ax (Ax.induction (LenOpen3646 p))) hb) hs

-- Actual length-rule instantiation at any physical carrier and params.
theorem lengthInd_instance3646 {n m:Nat}(p:OpenFormula (n+1))(t:Term m)(a:Fin n→Term m)
    (hbase:Derives [] (instanceOf (embedOpen p) z))
    (hstep:Derives [] (.imp (At3646 p (len (.var 0))) (At3646 p (succ (len (.var 0)))))):
    Derives [] (embedOpen (openSub (Fin.cases (len t) a) p)):=by
  have h:=Derives.sub a (lengthInd3646 p hbase hstep)
  simp only [List.map_nil,subst,open_embed_sub3622,LenOpen3646,open_comp3622] at h
  have hh:=Derives.allE t h
  simp only [instanceOf,open_embed_sub3622,open_comp3622] at hh
  have hm:subComp3622 (subComp3622 (head3646 (len (.var 0))) (liftSub a)) (plug t)=Fin.cases (len t) a:=by
    funext j;cases j using Fin.cases
    · rfl
    · exact instantiateWeaken t _
  rwa [hm] at hh

#print axioms template_inst3646
#print axioms atReplace3646
#print axioms head_comp3646
#print axioms lengthStepEq3646
#print axioms pindBase_len3646
#print axioms pindParent_len3646
#print axioms liftedBase3646
#print axioms lengthInd3646
#print axioms lengthInd_instance3646
end
end G3646
