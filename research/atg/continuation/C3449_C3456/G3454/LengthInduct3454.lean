import PaidCarrier3454
namespace G3446
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
open ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.BinaryPVProof ATG.BinaryPVInheritedInduction
open ATG.TwoSorted ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- The actual archived SharpExtra induction gives the semantic successor
form required below; this is derived, not a replacement axiom. -/
theorem sharp_step_sem (P:Structure)
    (hi:∀{n:Nat}(p:BForm (n+1)),Sharp p→∀x:Env P n,ATG.BinaryPVFOL.Holds P x (ordinaryIND p))
    {n:Nat}(p:BForm (n+1))(hp:Sharp p)(x:Env P n)
    (hb:ATG.BinaryPVFOL.Holds P (extend (smallZero P) x) (bEmbed p))
    (hs:∀y,ATG.BinaryPVFOL.Holds P (extend y x) (bEmbed p)→
      ATG.BinaryPVFOL.Holds P (extend (P.func .succ (fun _=>y)) x) (bEmbed p)):
    ∀y,ATG.BinaryPVFOL.Holds P (extend y x) (bEmbed p):=by
  have hh:=hi p hp x
  unfold ordinaryIND at hh
  have hz:value P (z:Term n) x=smallZero P:=by
    change P.func .zero (fun j=>value P (Fin.elim0 j) x)=P.func .zero Fin.elim0
    congr 1;funext j;exact Fin.elim0 j
  have hbase:ATG.BinaryPVFOL.Holds P x (instanceOf (bEmbed p) z):=
    (holds_instance P _ _ _).mpr (hz.symm ▸ hb)
  have hstep:ATG.BinaryPVFOL.Holds P x (.all (.imp (bEmbed p) (ordinaryParent p))):=by
    intro y hy
    unfold ordinaryParent
    rw [holds_subst,successor_env]
    exact hs y hy
  exact hh hbase hstep

def normMatrix {n:Nat}(a b:Map n)(c:Term n)(p:Formula):BForm (n+1):=
  normalize (bindMap (fun i=>len (a i))) (liftMap b) (budgetCarrier p (weaken c)) p

def guardMatrix {n:Nat}(a b:Map n)(c:Term n)(p:Formula):BForm (n+1):=
  .imp (.openF (.le (.var 0) (len (weaken c)))) (normMatrix a b c p)

theorem guardMatrix_sharp {n:Nat}(a b:Map n)(c:Term n)(p:Formula):Sharp (guardMatrix a b c p):=
  .imp (.openF _) (normalize_sharp p _ _ _)

variable {P:Structure}{M:Model}(B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)
variable (down:∀a b,P.le a (B.mag b)→∃u,B.mag u=a)
include H K down in
theorem normMatrix_exact {n:Nat}(x:Env P n)(a b:Map n)(c:Term n)(p:Formula)
    (hn:∀i,M.le (nEnv B x a i) (B.num (value P c x)))
    (hs:∀i,M.le (M.length (sEnv B x b i)) (B.num (value P c x)))
    (u:M.Num)(hu:M.le u (B.num (value P c x))):
    ATG.BinaryPVFOL.Holds P (extend (B.mag u) x) (bEmbed (normMatrix a b c p))↔
      Eval M (push u (nEnv B x a)) (sEnv B x b) p:=by
  let y:=extend (B.mag u) x
  let L:=B.num (value P c x)
  let v:=push u (nEnv B x a)
  have hv:∀i,M.le (v i) L:=by intro i;cases i with
    | zero=>exact hu
    | succ i=>exact hn i
  have hs':∀i,M.le (M.length (sEnv B y (liftMap b) i)) L:=by
    simpa only [y,s_lift] using hs
  have h0:=budget_within M H p L v (sEnv B y (liftMap b)) hv hs'
  have hL:B.num (value P (weaken c) y)=L:=congrArg B.num (value_weaken P c x (B.mag u))
  have h1:=budgetCarrier_dom B H K p y (weaken c) L (by rw [hL];exact H.refl _)
  have h2:=within_mono M H p _ _ _ _ h1 h0
  have hbase:∀i,value P (len (a i)) x=B.mag (nEnv B x a i):=fun i=>B.len_num _
  have ha:=boundBind B (fun i=>len (a i)) x (nEnv B x a) hbase u
  simpa only [normMatrix,y,v,s_lift] using
    (normalize_exact B down H.trans p y (bindMap (fun i=>len (a i))) (liftMap b) (budgetCarrier p (weaken c)) v ha h2)

theorem guardMatrix_sem {n:Nat}(x:Env P n)(a b:Map n)(c:Term n)(p:Formula)(y:P.Carrier):
    ATG.BinaryPVFOL.Holds P (extend y x) (bEmbed (guardMatrix a b c p))↔
      (P.le y (B.mag (B.num (value P c x)))→
         ATG.BinaryPVFOL.Holds P (extend y x) (bEmbed (normMatrix a b c p))):=by
  change (P.le y (value P (len (weaken c)) (extend y x))→_)↔_
  rw [show value P (len (weaken c)) (extend y x)=B.mag (B.num (value P c x)) from by
    change P.func .len (fun _=>value P (weaken c) (extend y x))=_
    rw [value_weaken]; exact B.len_num _]

-- Full old numeric induction from actual sharply bounded successor IND.
-- All indices in the length image have a represented carrier c.
include H K down in
theorem literal_num_induction
    (hi:∀{n:Nat}(p:BForm (n+1)),Sharp p→∀x:Env P n,ATG.BinaryPVFOL.Holds P x (ordinaryIND p))
    (letrans:∀a b c,P.le a b→P.le b c→P.le a c)
    (leSucc:∀a,P.le a (P.func .succ (fun _=>a)))
    (succMag:∀u,P.func .succ (fun _=>B.mag u)=B.mag (M.add u M.one))
    {n:Nat}(x:Env P n)(a b:Map n)(c:Term n)(p:Formula)
    (hn:∀i,M.le (nEnv B x a i) (B.num (value P c x)))
    (hs:∀i,M.le (M.length (sEnv B x b i)) (B.num (value P c x)))
    (hb:Eval M (push M.zero (nEnv B x a)) (sEnv B x b) p)
    (hstep:∀u,Eval M (push u (nEnv B x a)) (sEnv B x b) p→
       Eval M (push (M.add u M.one) (nEnv B x a)) (sEnv B x b) p)
    (u:M.Num)(hu:M.le u (B.num (value P c x))):
    Eval M (push u (nEnv B x a)) (sEnv B x b) p:=by
  let G:=guardMatrix a b c p
  have hg:Sharp G:=guardMatrix_sharp a b c p
  have hbase:ATG.BinaryPVFOL.Holds P (extend (smallZero P) x) (bEmbed G):=by
    rw [show smallZero P=B.mag M.zero from B.zero_eq]
    apply (guardMatrix_sem B x a b c p _).mpr
    intro _
    exact (normMatrix_exact B H K down x a b c p hn hs M.zero (H.zero _)).mpr hb
  have hsG:∀y,ATG.BinaryPVFOL.Holds P (extend y x) (bEmbed G)→
    ATG.BinaryPVFOL.Holds P (extend (P.func .succ (fun _=>y)) x) (bEmbed G):=by
    intro y h
    apply (guardMatrix_sem B x a b c p _).mpr
    intro hsucc
    have hy:=letrans _ _ _ (leSucc y) hsucc
    obtain ⟨v,rfl⟩:=down y _ hy
    have hv: M.le v _ := (B.le_eq _ _).mp hy
    have hnorm:ATG.BinaryPVFOL.Holds P (extend (B.mag v) x) (bEmbed (normMatrix a b c p)):=
      (guardMatrix_sem B x a b c p _).mp h hy
    have hOld:Eval M (push v (nEnv B x a)) (sEnv B x b) p:=
      (normMatrix_exact B H K down x a b c p hn hs v hv).mp hnorm
    have hsucc':M.le (M.add v M.one) (B.num (value P c x)):=
      (B.le_eq _ _).mp (by rw [←succMag];exact hsucc)
    rw [succMag]
    exact (normMatrix_exact B H K down x a b c p hn hs _ hsucc').mpr (hstep v hOld)
  have hf:=sharp_step_sem P hi G hg x hbase hsG (B.mag u)
  have hnorm:ATG.BinaryPVFOL.Holds P (extend (B.mag u) x) (bEmbed (normMatrix a b c p)):=
    (guardMatrix_sem B x a b c p _).mp hf ((B.le_eq _ _).mpr hu)
  exact (normMatrix_exact B H K down x a b c p hn hs u hu).mp hnorm

#print axioms sharp_step_sem
#print axioms guardMatrix_sharp
#print axioms normMatrix_exact
#print axioms guardMatrix_sem
#print axioms literal_num_induction
end
end G3446
