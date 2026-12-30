import OuterInit
import LiteralChain
namespace D2602
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open D2554.Formed D2554.Literal D2586
noncomputable section
set_option maxHeartbeats 3000000

def qTerm {n:Nat}(s x:Term n):Term n:=substTerm ![s,x] (quota (stateFrame (.var 0)) (.var 1))
def pTerm {n:Nat}(s x j p:Term n):Term n:=substTerm ![s,x,j,p]
  (priorIndex (stateFrame (.var 0)) (.var 1) (.var 2) (.var 3))
def dTerm {n:Nat}(s x j p:Term n):Term n:=substTerm ![s,x,j,p]
  (digitIndex (stateFrame (.var 0)) (.var 1) (.var 2) (.var 3))
def clTerm {n:Nat}(t x:Term n):Term n:=substTerm ![t,x] (indexClockT (.var 0) (len (.var 1)))
def aTerm {n:Nat}(s x p r:Term n):Term n:=substTerm ![s,x,p,r]
  (appendCell (stateFrame (.var 0)) (.var 1) (.var 2) (.var 3))

-- Actual sharply bounded dependent source-bound chain. The row checker
-- is fixed sourceStep, not an arbitrary checker parameter; it receives
-- raw source and paid width separately.
def chainAt {n:Nat}(x p s raw:Term n):Form n:=
  .and (.le (succ p) (qTerm s x))
    (.all (.imp (.le (succ (.var 0)) (len (weaken x)))
      (.eq (.app sourceStep ![.var 0,
        pTerm (weaken s) (weaken x) (.var 0) (weaken p),
        dTerm (weaken s) (weaken x) (.var 0) (weaken p),
        weaken s,weaken raw]) one)))

-- Context x,s,raw,t. Outer t provides the paid bound and clipping.
def tableBody : Form 5:=
  .and (.le (.var 0) (qTerm (.var 2) (.var 4)))
    (chainAt (clTerm (.var 4) (.var 1)) (.var 0) (.var 2) (.var 3))
def table : Form 4:=.some tableBody
def parent : Form 4:=
  subst (Fin.cases (ms (.var 0) one) (fun j=>Term.var j.succ)) table
def strictPind : Form 3:=
  .imp (instanceOf table z) (.imp (.all (.imp parent table)) (.all table))

-- Genuine terms/functions below all read the very same model, no
-- independently supplied numerical semantics.
def sucM (M:Structure)(a:M.Carrier):M.Carrier:=value M (succ (.var 0):Term 1) (fun _=>a)
def lenM (M:Structure)(a:M.Carrier):M.Carrier:=value M (len (.var 0):Term 1) (fun _=>a)
def halfM (M:Structure)(a:M.Carrier):M.Carrier:=value M (ms (.var 0) one:Term 1) (fun _=>a)
def clipM (M:Structure)(t x:M.Carrier):M.Carrier:=
  value M (indexClockT (.var 0) (len (.var 1)):Term 2) ![t,x]
def quotaM (M:Structure)(s x:M.Carrier):M.Carrier:=
  value M (quota (stateFrame (.var 0)) (.var 1):Term 2) ![s,x]
def priorM (M:Structure)(s x j p:M.Carrier):M.Carrier:=
  value M (priorIndex (stateFrame (.var 0)) (.var 1) (.var 2) (.var 3):Term 4) ![s,x,j,p]
def digitM (M:Structure)(s x j p:M.Carrier):M.Carrier:=
  value M (digitIndex (stateFrame (.var 0)) (.var 1) (.var 2) (.var 3):Term 4) ![s,x,j,p]
def appendM (M:Structure)(s x p r:M.Carrier):M.Carrier:=
  value M (appendCell (stateFrame (.var 0)) (.var 1) (.var 2) (.var 3):Term 4) ![s,x,p,r]
def acceptM (M:Structure)(raw s j q r:M.Carrier):Prop:=
  M.func sourceStep ![j,q,r,s,raw]=oneVal M
def chain (M:Structure)(raw s x p:M.Carrier):Prop:=
  M.le (sucM M p) (quotaM M s x) ∧
  ∀ j:M.Carrier,M.le (sucM M j) (lenM M x) →
    acceptM M raw s j (priorM M s x j p) (digitM M s x j p)

-- Generic compositional value application (of a fixed finite term,
-- not an assumed value law in the object arithmetic).
theorem value_subst_vec (M:Structure){n m:Nat}(f:Term m)(ts:Fin m→Term n)(e:Env M n):
    value M (substTerm ts f) e=value M f (fun j=>value M (ts j) e):=
  value_subst M ts f e

theorem suc_value (M:Structure){n:Nat}(a:Term n)(e:Env M n):
    value M (succ a) e=sucM M (value M a e):=rfl
theorem len_value (M:Structure){n:Nat}(a:Term n)(e:Env M n):
    value M (len a) e=lenM M (value M a e):=rfl

-- Use an explicit finite vector substitution equality for larger
-- constructed terms (simple definitional recursion is not relied on).
theorem quota_value (M:Structure){n:Nat}(s x:Term n)(e:Env M n):
    value M (qTerm s x) e=quotaM M (value M s e) (value M x e):=by
  rw [qTerm,value_subst]
  unfold quotaM envSub
  congr 1;funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>rw [Fin.eq_zero j];rfl

theorem prior_value (M:Structure){n:Nat}(s x j p:Term n)(e:Env M n):
    value M (pTerm s x j p) e=
      priorM M (value M s e) (value M x e) (value M j e) (value M p e):=by
  rw [pTerm,value_subst]
  unfold priorM envSub
  congr 1;funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>rw [Fin.eq_zero i];rfl

theorem digit_value (M:Structure){n:Nat}(s x j p:Term n)(e:Env M n):
    value M (dTerm s x j p) e=
      digitM M (value M s e) (value M x e) (value M j e) (value M p e):=by
  rw [dTerm,value_subst]
  unfold digitM envSub
  congr 1;funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>rw [Fin.eq_zero i];rfl

theorem clip_value (M:Structure){n:Nat}(t x:Term n)(e:Env M n):
    value M (clTerm t x) e=clipM M (value M t e) (value M x e):=by
  rw [clTerm,value_subst]
  unfold clipM envSub
  congr 1;funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>rw [Fin.eq_zero j];rfl

theorem app5_value (M:Structure){n:Nat}(env:Env M n)(c:Code 5)(a b s t u:Term n):
    value M (.app c ![a,b,s,t,u]) env =
      M.func c ![value M a env,value M b env,value M s env,value M t env,value M u env]:=by
  change M.func c (fun i=>value M (![a,b,s,t,u] i) env)=_
  congr 1;funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>cases i using Fin.cases with
        | zero=>rfl
        | succ i=>rw [Fin.eq_zero i];rfl

theorem chainAt_sem (M:Structure){n:Nat}(x p s raw:Term n)(e:Env M n):
  Holds M e (chainAt x p s raw) ↔
  chain M (value M raw e) (value M s e) (value M x e) (value M p e):=by
  unfold chainAt chain acceptM
  simp only [Holds,suc_value,len_value,quota_value,app5_value,prior_value,digit_value,one_value,value_weaken]
  rfl

theorem table_sem (M:Structure)(x s raw t:M.Carrier):
  Holds M ![x,s,raw,t] table ↔
  ∃ p:M.Carrier,M.le p (quotaM M s t) ∧
    chain M raw s (clipM M t x) p:=by
  change (∃ p:M.Carrier,Holds M (extend p (![x,s,raw,t]:Env M 4)) tableBody) ↔ _
  simp only [tableBody,Holds,quota_value,chainAt_sem,clip_value]
  rfl

#print axioms chainAt_sem
end
end D2602
