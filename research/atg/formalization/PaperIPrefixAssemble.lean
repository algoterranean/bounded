import PaperIPrefixAcquire

set_option linter.unusedSimpArgs false
namespace PaperI.PrefixAssemble
open ATG.TwoSorted ATG.PaperII PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire
open PaperI.TransitionProof PaperI.Native

/-- The DSL's numeric expressions commute with extending the de Bruijn
environment, once all their parameters have been bound. This works in an
arbitrary two-sorted model, with no arithmetic assumptions. -/
def Stable (a : E) (d : Nat) : Prop :=
  ∀ z≥d, a (z+1)=renameTerm Nat.succ id (a z)

def boundVar (d : Nat) : E := fun z=>.var (z-(d+1))

theorem stable_weaken {a : E} {d z : Nat} (h : Stable a d) (hz : d≤z) : Stable a z :=
  fun i hi=>h i (by omega)

theorem stable_free (i d : Nat) : Stable (free i) d := by
  intro z hz
  simp [free,renameTerm]
  omega

theorem stable_boundVar (d : Nat) : Stable (boundVar d) (d+1) := by
  intro z hz
  simp [boundVar,renameTerm]
  omega

theorem stable_N (i d : Nat) : Stable (N i) d := by
  intro z hz
  change natTerm i=renameTerm Nat.succ id (natTerm i)
  induction i with
  | zero=>rfl
  | succ i ih=>simp only [natTerm,renameTerm,←ih]

theorem stable_zero (d : Nat) : Stable zero d := by intro z hz;rfl
theorem stable_one (d : Nat) : Stable one d := by intro z hz;rfl

theorem stable_plus {d : Nat} {a b : E} (ha : Stable a d) (hb : Stable b d) : Stable (plus a b) d := by
  intro z hz
  simp only [plus,add,renameTerm,ha z hz,hb z hz]

theorem stable_times {d : Nat} {a b : E} (ha : Stable a d) (hb : Stable b d) : Stable (times a b) d := by
  intro z hz
  simp only [times,mul,renameTerm,ha z hz,hb z hz]

theorem stable_succ {d : Nat} {a : E} (ha : Stable a d) : Stable (succ a) d :=
  stable_plus ha (stable_one _)

theorem stable_span {d : Nat} {a : E} (ha : Stable a d) (k : Nat) : Stable (spanE a k) d := by
  intro z hz
  unfold spanE nPow
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [powT,PrefixAcquire.M,renameTerm,←ih,show succ a (z+1)=renameTerm Nat.succ id (succ a z) from stable_succ ha z hz]

def V (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (a : E) : M.Num :=
  evalTerm M n s (a d)

theorem shift_val {M : Model} {a : E} {d z : Nat} (h : Stable a d) (hz : d≤z)
    (n : NEnv M) (s : SEnv M) (i : M.Num) :
    V M (push i n) s (z+1) a=V M n s z a := by
  unfold V
  rw [h z hz,eval_renameTerm]
  rfl

theorem val_boundVar (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (i : M.Num) :
    V M (push i n) s (d+1) (boundVar d)=i := by
  simp [V,boundVar,evalTerm,push]

theorem eval_ex (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (a : E) (p : E→P) :
    Eval M n s (existsN a p d) ↔ ∃ i, M.le i (V M n s d a) ∧
      Eval M (push i n) s (p (boundVar d) (d+1)) := Iff.rfl

theorem eval_conj (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (p q : P) :
    Eval M n s (conj p q d) ↔ Eval M n s (p d) ∧ Eval M n s (q d) := Iff.rfl
theorem eval_disj (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (p q : P) :
    Eval M n s (disj p q d) ↔ Eval M n s (p d) ∨ Eval M n s (q d) := Iff.rfl
theorem eval_neg (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (p : P) :
    Eval M n s (NativeFormula.not p d) ↔ ¬Eval M n s (p d) := Iff.rfl
theorem eval_eqE (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (a b : E) :
    Eval M n s (eq a b d) ↔ V M n s d a=V M n s d b := Iff.rfl
theorem eval_ltE (n : NEnv listModel) (s : SEnv listModel) (d : Nat) (a b : E) :
    Eval listModel n s (lt a b d) ↔ (show Nat from V listModel n s d a)<V listModel n s d b := by
  exact Nat.lt_iff_le_and_ne.symm
theorem eval_false (M : Model) (n : NEnv M) (s : SEnv M) : Eval M n s .falsum ↔ False := Iff.rfl
theorem eval_true (M : Model) (n : NEnv M) (s : SEnv M) : Eval M n s .truth ↔ True := Iff.rfl

theorem val_plus (n : NEnv listModel) (s : SEnv listModel) (d : Nat) (a b : E) :
    V listModel n s d (plus a b)=(show Nat from V listModel n s d a)+(show Nat from V listModel n s d b) := rfl
theorem val_times (n : NEnv listModel) (s : SEnv listModel) (d : Nat) (a b : E) :
    V listModel n s d (times a b)=(show Nat from V listModel n s d a)*(show Nat from V listModel n s d b) := rfl
theorem val_succ (n : NEnv listModel) (s : SEnv listModel) (d : Nat) (a : E) :
    V listModel n s d (succ a)=(show Nat from V listModel n s d a)+1 := rfl
theorem val_N (n : NEnv listModel) (s : SEnv listModel) (d i : Nat) :
    V listModel n s d (N i)=i := eval_natTerm _ _ _
theorem val_zero (n : NEnv listModel) (s : SEnv listModel) (d : Nat) :
    V listModel n s d zero=(0:Nat) := rfl
theorem val_one (n : NEnv listModel) (s : SEnv listModel) (d : Nat) :
    V listModel n s d one=(1:Nat) := rfl
theorem val_spanE (n : NEnv listModel) (s : SEnv listModel) (d k : Nat) (a : E) :
    V listModel n s d (spanE a k)=span (V listModel n s d a) k :=
  val_span (a d) k n s
theorem val_free (M : Model) (n : NEnv M) (s : SEnv M) (d i : Nat) :
    V M n s d (free i)=n (d+i) := rfl

/-- Semantic values of a stable expression survive all added binders. This
convenient specialized rule rewrites the literal DSL in arbitrary models. -/
theorem shift_stable {M : Model} {a : E} {d : Nat} (h : Stable a d)
    (n : NEnv M) (s : SEnv M) (i : M.Num) :
    V M (push i n) s (d+1) a=V M n s d a :=
  shift_val h (Nat.le_refl _) n s i

theorem stable_vals_2 {M : Model} {a : E} {d : Nat} (h : Stable a d)
    (n : NEnv M) (s : SEnv M) (i j : M.Num) :
    V M (push j (push i n)) s (d+2) a=V M n s d a := by
  rw [shift_val h (by omega : d≤d+1),shift_stable h]

theorem stable_vals_3 {M : Model} {a : E} {d : Nat} (h : Stable a d)
    (n : NEnv M) (s : SEnv M) (i j k : M.Num) :
    V M (push k (push j (push i n))) s (d+3) a=V M n s d a := by
  rw [shift_val h (by omega : d≤d+2),stable_vals_2 h]

theorem stable_vals_4 {M : Model} {a : E} {d : Nat} (h : Stable a d)
    (n : NEnv M) (s : SEnv M) (i j k l : M.Num) :
    V M (push l (push k (push j (push i n)))) s (d+4) a=V M n s d a := by
  rw [shift_val h (by omega : d≤d+3),stable_vals_3 h]


def FieldRaw (L f v hn hp x step count pol : Nat) : Prop :=
  ∃ u≤L, 2*u+step*count=2*(count*(x+3))+step*(count*count) ∧
  ∃ a≤L,∃ b≤2,L=5+hn+u+3*a+4*b ∧
    (f=0 ∧ v=hn ∨ f=1 ∧ v=hp ∨ f=2 ∧ v=x ∨ f=3 ∧ v=step ∨
     f=4 ∧ v=count ∨ f=5 ∧ v=pol ∨ f=6 ∧ v=a ∨ f=7 ∧ v=b)

theorem std_le (a b : Nat) : listModel.le a b ↔ a≤b := Iff.rfl

set_option maxHeartbeats 4000000 in
theorem recordField_sem (n : NEnv listModel) (s : SEnv listModel) (d : Nat)
    (L f v hn hp x step count pol : E)
    (hL : Stable L d) (hf : Stable f d) (hv : Stable v d) (hhn : Stable hn d) (hhp : Stable hp d)
    (hx : Stable x d) (hst : Stable step d) (hc : Stable count d) (hpol : Stable pol d) :
    Eval listModel n s (recordFieldRel L f v hn hp x step count pol d) ↔
      FieldRaw (V listModel n s d L) (V listModel n s d f) (V listModel n s d v)
        (V listModel n s d hn) (V listModel n s d hp) (V listModel n s d x)
        (V listModel n s d step) (V listModel n s d count) (V listModel n s d pol) := by
  simp only [recordFieldRel,prefixRel,fixedOr,eval_ex,eval_conj,eval_disj,eval_eqE,eval_false,
    val_plus,val_times,val_N,val_zero,val_one,val_boundVar,FieldRaw,std_le,
    shift_stable hL,shift_stable hx,shift_stable hst,shift_stable hc,
    stable_vals_3 hL,stable_vals_3 hf,stable_vals_3 hv,stable_vals_3 hhn,stable_vals_3 hhp,
    stable_vals_3 hx,stable_vals_3 hst,stable_vals_3 hc,stable_vals_3 hpol,
    stable_vals_2 (stable_boundVar d),shift_stable (stable_boundVar (d+1)),val_boundVar,
    Nat.add_zero,or_false]
  rfl

theorem fieldRaw_record (L f v : Nat) (r : Record) :
    FieldRaw L f v r.headName (natV r.headPositive) r.tailStart r.tailStep r.tailCount (natV r.tailPositive) ↔
      FieldLocal L f v r := Iff.rfl

theorem fieldRaw_exact (L f v : Nat) (r : Record) (hf : f<8)
    (hL : (clauseTokens r.clause).length+6≤L) :
    FieldRaw L f v r.headName (natV r.headPositive) r.tailStart r.tailStep r.tailCount (natV r.tailPositive) ↔
      v=(paddedDescriptor L r).field f := by
  rw [fieldRaw_record,←field_formula_local L f v r (fun _=>[])]
  exact field_formula_exact L f v r (fun _=>[]) hf hL


def RecRaw (L f v : Nat) (r : Record) : Prop :=
  FieldRaw L f v r.headName (natV r.headPositive) r.tailStart r.tailStep r.tailCount (natV r.tailPositive)

theorem recRaw_exact (L f v : Nat) (r : Record) (hf : f<8) (hL : (clauseTokens r.clause).length+6≤L) :
    RecRaw L f v r ↔ v=(paddedDescriptor L r).field f :=
  fieldRaw_exact L f v r hf hL

set_option maxHeartbeats 4000000 in
theorem slotField_sem (n : NEnv listModel) (s : SEnv listModel) (d : Nat)
    (L f v y tag x count stride j : E)
    (hL : Stable L d) (hf : Stable f d) (hv : Stable v d) (hy : Stable y d) (_ht : Stable tag d)
    (hx : Stable x d) (hc : Stable count d) (hs : Stable stride d) (hj : Stable j d)
    (hk : (show Nat from V listModel n s d tag)≤5) :
    Eval listModel n s (slotFieldRel L f v y tag x count stride j d) ↔
      RecRaw (V listModel n s d L) (V listModel n s d f) (V listModel n s d v)
        (gateRecord (V listModel n s d y) (V listModel n s d tag)
          (V listModel n s d x) (V listModel n s d count) (V listModel n s d stride) (V listModel n s d j)) := by
  have hxx := stable_plus (stable_plus hx (stable_N 2 d)) (stable_times hj hs)
  simp (disch := solve_by_elim [stable_N,stable_zero,stable_one,stable_plus,stable_times]) only
    [slotFieldRel,fixedOr,eval_conj,eval_disj,eval_neg,eval_false,eval_eqE,eval_ltE,
     unitFieldRel,pairFieldRel,idleFieldRel,recordField_sem,val_plus,val_times,val_N,val_zero,val_one,
     or_false]
  generalize he : V listModel n s d tag=k at hk ⊢
  generalize hjj : V listModel n s d j=jj
  generalize hcc : V listModel n s d count=cc
  change Nat at k jj cc
  change k≤5 at hk
  clear he hjj hcc
  have casesk : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
  rcases casesk with hk'|hk'|hk'|hk'|hk'|hk' <;> subst k
  all_goals simp [listModel,gateRecord,RecRaw,unitRecord,pairRecord,rangeRecord,idleRecord,natV]
  all_goals try (by_cases h0 : jj=0 <;> by_cases h1 : jj=1 <;> simp [h0,h1] <;> omega)
  all_goals by_cases hlt : jj<cc <;> by_cases heq : jj=cc <;> simp [hlt,heq] <;> omega


theorem spec_updateW (d : Nat) (e : Params) (W : Nat) (p : Expr) :
    spec d {e with W:=W} p ↔ spec d e p := by
  induction d generalizing e p with
  | zero=>cases p <;> rfl
  | succ d ih=>
    cases p with
    | atom i | constant b=>rfl
    | not p=>
      simp only [spec,Params.root,Params.child]
      exact or_congr Iff.rfl (ih {e with base:=childBase e.B d e.base 0} p)
    | all n ps | any n ps=>
      simp only [spec,Params.root,Params.child]
      apply or_congr Iff.rfl
      exact exists_congr (fun i=>ih {e with base:=childBase e.B d e.base i.val} (ps i))

theorem spec_to_param (d : Nat) (g : Params) (p : Expr) :
    spec d g p ↔ spec d (param g.B g.base g.node g.tag g.arg g.count g.stride) p := by
  rw [←spec_updateν d g (fun _=>0) p,←spec_updateW d {g with ν:=fun _=>0} 0 p]
  rfl

theorem gateRel_sem (d z : Nat) (p : Formula) (h : NoSE p=true)
    (ν : Nat→E) (W B base node tag arg c stride : E) (n : NEnv listModel) (X F : Word) :
    let s:=traceStrings X [] F
    Eval listModel n s (gateRel d p ν W B base node tag arg c stride z) ↔
      spec d (param (V listModel n s z B) (V listModel n s z base)
        (V listModel n s z node) (V listModel n s z tag) (V listModel n s z arg)
        (V listModel n s z c) (V listModel n s z stride))
        (expand X F (V listModel n s z W) (fun i=>V listModel n s z (ν i)) p) := by
  dsimp only
  rw [gateRel,acquire_exact _ _ _ _ _ _ h,spec_to_param]
  rfl

set_option maxHeartbeats 4000000 in
theorem hasGate_sem (d z : Nat) (p : Formula) (h : NoSE p=true) (ν : Nat→E)
    (W B node D : E) (n : NEnv listModel) (X F : Word)
    (hν : ∀ i,Stable (ν i) z) (hW : Stable W z) (hB : Stable B z) (hn : Stable node z) (hD : Stable D z)
    (act : E→E→E→E→P) (R : Nat→Nat→Nat→Nat→Prop)
    (ha : ∀ k x c r : Nat,k≤5→ (
      Eval listModel (push r (push c (push x (push k n)))) (traceStrings X [] F)
        (act (boundVar z) (boundVar (z+1)) (boundVar (z+2)) (boundVar (z+3)) (z+4)) ↔ R k x c r)) :
    let s:=traceStrings X [] F
    Eval listModel n s (hasGate d p ν W B node D act z) ↔
      ∃ k≤5,∃ x≤(show Nat from V listModel n s z D),∃ c≤(show Nat from V listModel n s z D),∃ r≤(show Nat from V listModel n s z D),
        spec d (param (V listModel n s z B) (V listModel n s z W) (V listModel n s z node) k x c r)
          (expand X F (V listModel n s z W) (fun i=>V listModel n s z (ν i)) p) ∧ R k x c r := by
  dsimp only
  simp only [hasGate,eval_ex,eval_conj,gateRel_sem _ _ _ h,val_N,std_le,shift_stable hD,
    stable_vals_2 hD,stable_vals_3 hD,stable_vals_4 hB,stable_vals_4 hW,stable_vals_4 hn,
    stable_vals_4 (hν _),stable_vals_3 (stable_boundVar z),stable_vals_2 (stable_boundVar (z+1)),
    shift_stable (stable_boundVar (z+2)),val_boundVar]
  constructor
  · rintro ⟨k,hk,x,hx,c,hc,r,hr,hgate,hact⟩
    exact ⟨k,hk,x,hx,c,hc,r,hr,hgate,(ha k x c r hk).mp hact⟩
  · rintro ⟨k,hk,x,hx,c,hc,r,hr,hgate,hact⟩
    exact ⟨k,hk,x,hx,c,hc,r,hr,hgate,(ha k x c r hk).mpr hact⟩


def GateExists (W B d D y : Nat) (e : Expr) : Prop :=
  ∃ k≤5,∃ x≤D,∃ c≤D,∃ r≤D,spec d (param B W y k x c r) e

def NodeField (W B d D L y j f v : Nat) (e : Expr) : Prop :=
  (∃ k≤5,∃ x≤D,∃ c≤D,∃ r≤D,spec d (param B W y k x c r) e ∧ RecRaw L f v (gateRecord y k x c r j)) ∨
      (¬GateExists W B d D y e ∧ RecRaw L f v idleRecord)

def nodeFieldRel (d : Nat) (p : Formula) (ν : Nat→E)
    (W B L D node j f v : E) : P :=
  disj (hasGate d p ν W B node D (fun k x c s=>slotFieldRel L f v node k x c s j))
    (conj (NativeFormula.not (hasGate d p ν W B node D (fun _ _ _ _=>fun _=>.truth))) (idleFieldRel L f v))

set_option maxHeartbeats 4000000 in
theorem nodeField_sem (d z : Nat) (p : Formula) (h : NoSE p=true) (ν : Nat→E)
    (W B L D y j f v : E) (n : NEnv listModel) (X F : Word)
    (hν : ∀ i,Stable (ν i) z) (hW : Stable W z) (hB : Stable B z) (hL : Stable L z)
    (hD : Stable D z) (hy : Stable y z) (hj : Stable j z) (hf : Stable f z) (hv : Stable v z) :
    let s:=traceStrings X [] F
    Eval listModel n s (nodeFieldRel d p ν W B L D y j f v z) ↔
      NodeField (V listModel n s z W) (V listModel n s z B) d (V listModel n s z D)
        (V listModel n s z L) (V listModel n s z y) (V listModel n s z j) (V listModel n s z f) (V listModel n s z v)
        (expand X F (V listModel n s z W) (fun i=>V listModel n s z (ν i)) p) := by
  let s:=traceStrings X [] F
  have ha : ∀ k x c r : Nat,k≤5→
    (Eval listModel (push r (push c (push x (push k n)))) s
      (slotFieldRel L f v y (boundVar z) (boundVar (z+1)) (boundVar (z+2)) (boundVar (z+3)) j (z+4)) ↔
      RecRaw (V listModel n s z L) (V listModel n s z f) (V listModel n s z v)
        (gateRecord (V listModel n s z y) k x c r (V listModel n s z j))) := by
    intro k x c r hk
    have htag : V listModel (push r (push c (push x (push k n)))) s (z+4) (boundVar z)=k := by
      rw [stable_vals_3 (stable_boundVar z),val_boundVar]
    rw [slotField_sem _ _ _ _ _ _ _ _ _ _ _ _ (stable_weaken hL (by omega)) (stable_weaken hf (by omega))
      (stable_weaken hv (by omega)) (stable_weaken hy (by omega))
      (stable_weaken (stable_boundVar z) (by omega))
      (stable_weaken (stable_boundVar (z+1)) (by omega))
      (stable_weaken (stable_boundVar (z+2)) (by omega))
      (stable_boundVar (z+3)) (stable_weaken hj (by omega)) (by rw [htag];exact hk)]
    simp only [stable_vals_4 hL,stable_vals_4 hf,stable_vals_4 hv,stable_vals_4 hy,stable_vals_4 hj,htag,
      stable_vals_2 (stable_boundVar (z+1)),shift_stable (stable_boundVar (z+2)),val_boundVar]
  have hb : ∀ k x c r : Nat,k≤5→
    (Eval listModel (push r (push c (push x (push k n)))) s .truth ↔ True) := by intros;rfl
  have hA:=hasGate_sem d z p h ν W B y D n X F hν hW hB hy hD (fun k x c r=>slotFieldRel L f v y k x c r j) (fun k x c r=>RecRaw (V listModel n s z L) (V listModel n s z f) (V listModel n s z v) (gateRecord (V listModel n s z y) k x c r (V listModel n s z j))) ha
  have hB':=hasGate_sem d z p h ν W B y D n X F hν hW hB hy hD (fun _ _ _ _=>fun _=>.truth) _ hb
  dsimp only at hA hB' ⊢
  rw [nodeFieldRel,eval_disj,hA,eval_conj,eval_neg,hB']
  simp only [NodeField,GateExists,and_true,idleFieldRel,unitFieldRel,
    recordField_sem _ _ _ _ _ _ _ _ _ _ _ _ hL hf hv (stable_zero _) (stable_zero _) (stable_zero _) (stable_zero _) (stable_zero _) (stable_zero _),
    val_zero,RecRaw,idleRecord,unitRecord,natV]
  rfl

def RowField (W B d D L row f v : Nat) (e : Expr) : Prop :=
  (∃ off<span B d,∃ j≤B+1,row=off*(B+2)+j ∧ NodeField W B d D L (W+off) j f v e) ∨
  (row=span B d*(B+2) ∧ RecRaw L f v (unitRecord (W+2) true)) ∨
  (row=span B d*(B+2)+1 ∧ RecRaw L f v (pairRecord (W+span B d+1) true (W+span B d+1) false))

set_option maxHeartbeats 4000000 in
theorem rowField_sem (d z : Nat) (p : Formula) (h : NoSE p=true) (ν : Nat→E)
    (W B L D row f v : E) (n : NEnv listModel) (X F : Word)
    (hν : ∀ i,Stable (ν i) z) (hW : Stable W z) (hB : Stable B z) (hL : Stable L z)
    (hD : Stable D z) (hr : Stable row z) (hf : Stable f z) (hv : Stable v z) :
    let s:=traceStrings X [] F
    Eval listModel n s (rowFieldRel d p ν W B L D row f v z) ↔
      RowField (V listModel n s z W) (V listModel n s z B) d (V listModel n s z D)
        (V listModel n s z L) (V listModel n s z row) (V listModel n s z f) (V listModel n s z v)
        (expand X F (V listModel n s z W) (fun i=>V listModel n s z (ν i)) p) := by
  let s:=traceStrings X [] F
  have hnode : ∀ i j : Nat,
    Eval listModel (push j (push i n)) s
      (nodeFieldRel d p ν W B L D (plus W (boundVar z)) (boundVar (z+1)) f v (z+2)) ↔
      NodeField (V listModel n s z W) (V listModel n s z B) d (V listModel n s z D)
        (V listModel n s z L) ((show Nat from V listModel n s z W)+i) j (V listModel n s z f) (V listModel n s z v)
        (expand X F (V listModel n s z W) (fun i=>V listModel n s z (ν i)) p) := by
    intro i j
    have hh:=nodeField_sem d (z+2) p h ν W B L D (plus W (boundVar z)) (boundVar (z+1)) f v (push j (push i n)) X F
      (fun i=>stable_weaken (hν i) (by omega)) (stable_weaken hW (by omega)) (stable_weaken hB (by omega))
      (stable_weaken hL (by omega)) (stable_weaken hD (by omega))
      (stable_plus (stable_weaken hW (by omega)) (stable_weaken (stable_boundVar z) (by omega)))
      (stable_boundVar (z+1)) (stable_weaken hf (by omega)) (stable_weaken hv (by omega))
    dsimp only at hh
    rw [hh]
    simp only [stable_vals_2 hW,stable_vals_2 hB,stable_vals_2 hL,stable_vals_2 hD,stable_vals_2 hf,stable_vals_2 hv,
      stable_vals_2 (hν _),val_plus,shift_stable (stable_boundVar z),val_boundVar]
    rfl
  dsimp only
  unfold rowFieldRel
  change Eval listModel n s (fixedOr [
      existsN (spanE B d) fun off=>conj (lt off (spanE B d))
        (existsN (succ B) fun j=>conj (eq row (plus (times off (plus B (N 2))) j))
          (nodeFieldRel d p ν W B L D (plus W off) j f v)),
      conj (eq row (realRows W B d)) (unitFieldRel L f v (plus W (N 2)) one),
      conj (eq row (succ (realRows W B d)))
        (pairFieldRel L f v (plus (plus W (spanE B d)) one) one (plus (plus W (spanE B d)) one) zero)] z) ↔ _
  have hlast:=stable_plus (stable_plus hW (stable_span hB d)) (stable_one z)
  simp (disch := solve_by_elim [stable_zero,stable_one,stable_N,stable_plus,stable_times]) only
      [fixedOr,eval_ex,eval_conj,eval_disj,eval_eqE,eval_ltE,eval_false,or_false,
       hnode,unitFieldRel,pairFieldRel,recordField_sem,
       val_spanE,shift_stable hB,shift_stable (stable_span hB d),val_succ,val_plus,val_times,val_N,val_zero,val_one,
       stable_vals_2 hr,stable_vals_2 hB,shift_stable (stable_boundVar z),val_boundVar,
       realRows,RowField,RecRaw,unitRecord,pairRecord,natV,std_le]
  constructor
  · rintro (⟨i,_,hi,j,hj,he,hp⟩|h|h)
    · exact Or.inl ⟨i,hi,j,hj,he,hp⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨i,hi,j,hj,he,hp⟩|h|h)
    · exact Or.inl ⟨i,Nat.le_of_lt hi,hi,j,hj,he,hp⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)


def rows (B d : Nat) := span B d*(B+2)+2
def tableAddr (D row f v : Nat) := (row*8+f)*(D+1)+v

def TableCoordinate (W B d D L j : Nat) (e : Expr) : Prop :=
  j=rows B d*8*(D+1) ∨
  ∃ row<rows B d,∃ f≤7,∃ v≤D,j=tableAddr D row f v ∧ RowField W B d D L row f v e

set_option maxHeartbeats 4000000 in
theorem tableBit_sem (d z : Nat) (p : Formula) (h : NoSE p=true) (ν : Nat→E)
    (W B L D j : E) (n : NEnv listModel) (X F : Word)
    (hν : ∀ i,Stable (ν i) z) (hW : Stable W z) (hB : Stable B z) (hL : Stable L z)
    (hD : Stable D z) (hj : Stable j z) :
    let s:=traceStrings X [] F
    Eval listModel n s (acquireBitRel d p ν W B L D j z) ↔
      TableCoordinate (V listModel n s z W) (V listModel n s z B) d (V listModel n s z D)
        (V listModel n s z L) (V listModel n s z j)
        (expand X F (V listModel n s z W) (fun i=>V listModel n s z (ν i)) p) := by
  let s:=traceStrings X [] F
  have hrow : ∀ i f v : Nat,
    Eval listModel (push v (push f (push i n))) s
      (rowFieldRel d p ν W B L D (boundVar z) (boundVar (z+1)) (boundVar (z+2)) (z+3)) ↔
      RowField (V listModel n s z W) (V listModel n s z B) d (V listModel n s z D)
        (V listModel n s z L) i f v
        (expand X F (V listModel n s z W) (fun i=>V listModel n s z (ν i)) p) := by
    intro i f v
    have hh:=rowField_sem d (z+3) p h ν W B L D (boundVar z) (boundVar (z+1)) (boundVar (z+2))
      (push v (push f (push i n))) X F (fun j=>stable_weaken (hν j) (by omega))
      (stable_weaken hW (by omega)) (stable_weaken hB (by omega))
      (stable_weaken hL (by omega)) (stable_weaken hD (by omega))
      (stable_weaken (stable_boundVar z) (by omega))
      (stable_weaken (stable_boundVar (z+1)) (by omega)) (stable_boundVar (z+2))
    dsimp only at hh
    rw [hh]
    simp only [stable_vals_3 hW,stable_vals_3 hB,stable_vals_3 hL,stable_vals_3 hD,stable_vals_3 (hν _),
      stable_vals_2 (stable_boundVar z),shift_stable (stable_boundVar (z+1)),val_boundVar]
    rfl
  dsimp only
  simp only [acquireBitRel,eval_disj,eval_eqE,eval_ex,eval_conj,eval_ltE,
    tableMarker,tableRows,realRows,fieldAddr,val_succ,val_plus,val_times,val_N,val_spanE,
    shift_stable hB,stable_vals_2 hD,stable_vals_3 hD,stable_vals_3 hj,stable_vals_2 (stable_boundVar z),
    shift_stable (stable_boundVar (z+1)),val_boundVar,hrow,std_le,TableCoordinate,rows,tableAddr]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,_,hr,f,hf,v,hv,he,hp⟩
    exact ⟨r,hr,f,hf,v,hv,he,(hrow r f v).mp hp⟩
  · rintro ⟨r,hr,f,hf,v,hv,he,hp⟩
    exact ⟨r,Nat.le_of_lt hr,hr,f,hf,v,hv,he,(hrow r f v).mpr hp⟩

theorem nativeν_stable (i z : Nat) : Stable (nativeν i) z := by
  unfold nativeν
  split <;> try apply stable_free
  split <;> try apply stable_free
  split <;> apply stable_free

/-- Exact coordinate semantics of the actual fixed native formula, prior
to selecting the unique row descriptor. -/
theorem nativeTable_sem (k : Kind) (n : NEnv listModel) (X F : Word) :
    let s:=traceStrings X [] F
    let p:=PaperI.RankFormula.validNativeTraceFormula k
    let d:=formulaDepth p
    Eval listModel n s (nativeTableFormula k) ↔
      TableCoordinate (n 5) (n 6) d (n 8) (n 7) (n 0) (expand X F (n 5) (fun i=>n (if i=0 then 1 else if i=1 then 2 else if i=2 then 3 else 4)) p) := by
  dsimp only
  have hh:=tableBit_sem (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)) 0
    (PaperI.RankFormula.validNativeTraceFormula k) (native_NoSE k) nativeν
    (free 5) (free 6) (free 7) (free 8) (free 0) n X F
    (fun i=>nativeν_stable i 0) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _)
  dsimp only at hh
  change _ ↔ _
  rw [nativeTableFormula,hh]
  simp only [val_free,Nat.zero_add]
  have he : (fun i=>V listModel n (traceStrings X [] F) 0 (nativeν i)) =
      (fun i=>n (if i=0 then 1 else if i=1 then 2 else if i=2 then 3 else 4)) := by
    funext i
    unfold nativeν
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  rw [he]


theorem param_root_unique {B base y k x c s k' x' c' s' tag arg cnt step : Nat}
    (h : (param B base y k x c s).root tag arg cnt step)
    (h' : (param B base y k' x' c' s').root tag arg cnt step) :
    k=k'∧x=x'∧c=c'∧s=s' := by
  rcases h with ⟨_,hk,hx,hc,hs⟩
  rcases h' with ⟨_,hk',hx',hc',hs'⟩
  exact ⟨hk.trans hk'.symm,hx.trans hx'.symm,hc.trans hc'.symm,hs.trans hs'.symm⟩

theorem spec_child_inside {W B d base y k x c s i : Nat} {e : Expr}
    (hw : Well W B d e) (hW : W≤base) (h : spec d (param B (childBase B d base i) y k x c s) e) :
    InChild B d base i y := by
  have hb:=spec_bounds W d (param B (childBase B d base i) y k x c s) e hw
    (by change W≤childBase B d base i;have:=child_lo B d base i;omega) h
  exact ⟨hb.1,hb.2.1⟩

theorem not_root_child {B d base y i : Nat} (h : InChild B d base i y) : y≠base := by
  have hlo:=child_lo B d base i
  have hh:=h.1
  omega

theorem spec_unique (W B d base y k x c s k' x' c' s' : Nat) (e : Expr)
    (hw : Well W B d e) (hW : W≤base)
    (h : spec d (param B base y k x c s) e) (h' : spec d (param B base y k' x' c' s') e) :
    k=k'∧x=x'∧c=c'∧s=s' := by
  induction d generalizing base e with
  | zero =>
    cases e
    all_goals exact param_root_unique h h'
  | succ d ih =>
    cases e with
    | atom i | constant b=>exact param_root_unique h h'
    | not p =>
      simp only [spec,param_child] at h h'
      rcases h with h|h <;> rcases h' with h'|h'
      · exact param_root_unique h h'
      · exact False.elim ((not_root_child (spec_child_inside hw.2 hW h')) h.1)
      · exact False.elim ((not_root_child (spec_child_inside hw.2 hW h)) h'.1)
      · exact ih _ _ hw.2 (by have:=child_lo B d base 0;omega) h h'
    | all n ps | any n ps =>
      simp only [spec,param_child] at h h'
      rcases h with h|⟨i,h⟩ <;> rcases h' with h'|⟨j,h'⟩
      · exact param_root_unique h h'
      · exact False.elim ((not_root_child (spec_child_inside (hw.2 j) hW h')) h.1)
      · exact False.elim ((not_root_child (spec_child_inside (hw.2 i) hW h)) h'.1)
      · have hi:=spec_child_inside (hw.2 i) hW h
        have hj:=spec_child_inside (hw.2 j) hW h'
        have he : i=j := Fin.ext (child_disjoint hi hj)
        subst j
        exact ih _ _ (hw.2 i) (by have:=child_lo B d base i.val;omega) h h'

/-- The choice below is solely for the standard finite interpretation;
the actual V0 table generator uses bounded comprehension instead. -/
noncomputable def selectedNode (W B d D y j : Nat) (e : Expr) : Record := by
  classical
  exact if h : GateExists W B d D y e then
    let k:=h.choose
    let x:=h.choose_spec.2.choose
    let c:=h.choose_spec.2.choose_spec.2.choose
    let r:=h.choose_spec.2.choose_spec.2.choose_spec.2.choose
    gateRecord y k x c r j
  else idleRecord

theorem selectedNode_active (W B d D y j k x c r : Nat) (e : Expr)
    (hw : Well W B d e) (hk : k≤5) (hx : x≤D) (hc : c≤D) (hr : r≤D)
    (h : spec d (param B W y k x c r) e) :
    selectedNode W B d D y j e=gateRecord y k x c r j := by
  classical
  have he : GateExists W B d D y e:=⟨k,hk,x,hx,c,hc,r,hr,h⟩
  unfold selectedNode
  rw [dif_pos he]
  have hs:=he.choose_spec.2.choose_spec.2.choose_spec.2.choose_spec.2
  obtain ⟨h1,h2,h3,h4⟩ := spec_unique W B d W y _ _ _ _ k x c r e hw (by omega) hs h
  let q : Nat×Nat×Nat×Nat := (he.choose,he.choose_spec.2.choose,he.choose_spec.2.choose_spec.2.choose,he.choose_spec.2.choose_spec.2.choose_spec.2.choose)
  have hq : q=(k,x,c,r) := by
    apply Prod.ext
    · exact h1
    · apply Prod.ext
      · exact h2
      · apply Prod.ext
        · exact h3
        · exact h4
  exact congrArg (fun q : Nat×Nat×Nat×Nat=>gateRecord y q.1 q.2.1 q.2.2.1 q.2.2.2 j) hq

theorem nodeField_selected (W B d D L y j f v : Nat) (e : Expr) (hw : Well W B d e) :
    NodeField W B d D L y j f v e ↔ RecRaw L f v (selectedNode W B d D y j e) := by
  classical
  by_cases he : GateExists W B d D y e
  · constructor
    · rintro (⟨k,hk,x,hx,c,hc,r,hr,hs,hf⟩|⟨hf,_⟩)
      · rwa [selectedNode_active W B d D y j k x c r e hw hk hx hc hr hs]
      · contradiction
    · intro h
      obtain ⟨k,hk,x,hx,c,hc,r,hr,hs⟩:=he
      exact Or.inl ⟨k,hk,x,hx,c,hc,r,hr,hs,by simpa only [selectedNode_active W B d D y j k x c r e hw hk hx hc hr hs] using h⟩
  · unfold selectedNode
    rw [dif_neg he]
    constructor
    · rintro (⟨k,hk,x,hx,c,hc,r,hr,hs,hf⟩|⟨_,hf⟩)
      · exact False.elim (he ⟨k,hk,x,hx,c,hc,r,hr,hs⟩)
      · exact hf
    · exact fun h=>Or.inr ⟨he,h⟩


theorem divmod_rect (n k : Nat) (hk : 0<k) : n=n/k*k+n%k ∧ n%k<k := by
  exact ⟨by have h:=Nat.mod_add_div n k;rw [Nat.mul_comm] at h;omega,Nat.mod_lt _ hk⟩

theorem div_lt_bound {n k r : Nat} (hk : 0<k) (hn : n<r*k) : n/k<r := by
  have he:=(divmod_rect n k hk).1
  by_cases h : n/k<r
  · exact h
  · have hm:=Nat.mul_le_mul_right k (by omega : r≤n/k)
    omega

noncomputable def selectedRow (W B d D row : Nat) (e : Expr) : Record :=
  if row<span B d*(B+2) then selectedNode W B d D (W+row/(B+2)) (row%(B+2)) e
  else if row=span B d*(B+2) then unitRecord (W+2) true
  else pairRecord (W+span B d+1) true (W+span B d+1) false

theorem rowField_selected (W B d D L row f v : Nat) (e : Expr) (hw : Well W B d e)
    (hr : row<rows B d) :
    RowField W B d D L row f v e ↔ RecRaw L f v (selectedRow W B d D row e) := by
  unfold RowField selectedRow
  by_cases h : row<span B d*(B+2)
  · rw [if_pos h]
    have h1 : row≠span B d*(B+2) := by omega
    have h2 : row≠span B d*(B+2)+1 := by omega
    simp only [h1,h2,false_and,or_false]
    have hdiv:=divmod_rect row (B+2) (by omega)
    have hoff:=div_lt_bound (by omega : 0<B+2) h
    constructor
    · rintro ⟨i,hi,j,hj,he,hp⟩
      obtain ⟨hi',hj'⟩:=ATGPaperIIIModEntail.rect_unique (B+2) i (row/(B+2)) j (row%(B+2)) (by omega) (by omega) hdiv.2 (he.symm.trans hdiv.1)
      subst i;subst j
      exact (nodeField_selected W B d D L _ _ f v e hw).mp hp
    · intro hR
      exact ⟨row/(B+2),hoff,row%(B+2),by have:=hdiv.2;omega,hdiv.1,
        (nodeField_selected W B d D L _ _ f v e hw).mpr hR⟩
  · rw [if_neg h]
    have hnone : ¬ ∃ i<span B d,∃ j≤B+1,row=i*(B+2)+j∧NodeField W B d D L (W+i) j f v e := by
      rintro ⟨i,hi,j,hj,he,hp⟩
      have hb:=ATGPaperIIIModEntail.rect_bound (B+2) i (span B d-1) j (by omega) (by omega)
      have hs : span B d-1+1=span B d := by have:=span_pos B d;omega
      rw [hs] at hb
      exact h (he ▸ hb)
    simp only [hnone,false_or]
    unfold rows at hr
    by_cases he : row=span B d*(B+2)
    · simp [he]
    · have he' : row=span B d*(B+2)+1 := by omega
      simp [he,he']

noncomputable def selectedTable (W B d D L : Nat) (e : Expr) : List Descriptor :=
  List.ofFn (fun i:Fin (rows B d)=>paddedDescriptor L (selectedRow W B d D i.val e))

theorem selectedTable_length (W B d D L : Nat) (e : Expr) :
    (selectedTable W B d D L e).length=rows B d := by unfold selectedTable;rw [List.length_ofFn]

theorem selectedTable_get (W B d D L : Nat) (e : Expr) (row : Nat) (hr : row<rows B d) :
    (selectedTable W B d D L e).getD row dummyDesc=paddedDescriptor L (selectedRow W B d D row e) := by
  have hi : row<(selectedTable W B d D L e).length := by rwa [selectedTable_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  unfold selectedTable
  rw [List.getElem_ofFn]

theorem rowField_physical (W B d D L row f v : Nat) (e : Expr) (hw : Well W B d e)
    (hr : row<rows B d) (hf : f<8) (hv : v≤D)
    (hL : (clauseTokens (selectedRow W B d D row e).clause).length+6≤L) :
    RowField W B d D L row f v e ↔
      bitAt (tableWire D (selectedTable W B d D L e)) (tableAddr D row f v) := by
  rw [rowField_selected W B d D L row f v e hw hr,recRaw_exact _ _ _ _ hf hL]
  unfold tableAddr
  rw [table_field_bit D _ (by simpa [selectedTable_length] using hr) hf hv,selectedTable_get _ _ _ _ _ _ _ hr]

theorem tableWire_length (D : Nat) (ds : List Descriptor) :
    (tableWire D ds).length=ds.length*8*(D+1)+1 := by
  unfold tableWire
  have h:=(listCodec (descCodec D) ds.length).encode_size _ (table_wire_good D ds)
  rw [mark,List.length_append,h,listCodec_size,descCodec,listCodec_size]
  simp [bitsCodec,Nat.mul_assoc]


theorem tableWire_marker (D : Nat) (ds : List Descriptor) :
    bitAt (tableWire D ds) (ds.length*8*(D+1)) := by
  unfold tableWire bitAt
  have h:=(listCodec (descCodec D) ds.length).encode_size _ (table_wire_good D ds)
  rw [listCodec_size,descCodec,listCodec_size] at h
  simp [bitsCodec,Nat.mul_assoc] at h
  rw [Nat.mul_assoc,←h,mark]
  let w:=(listCodec (descCodec D) ds.length).encode (ds.map (descriptorWire D))
  change (w++[true]).getD (w.length+0) false=true
  rw [PaperI.DynamicProof.append_getD_right]
  rfl

theorem tableAddr_inside {D row f v R : Nat} (hr : row<R) (hf : f<8) (hv : v≤D) :
    tableAddr D row f v<R*8*(D+1) := by
  have hrf:=ATGPaperIIIModEntail.rect_bound 8 row (R-1) f (by omega) hf
  have hR : R-1+1=R := by omega
  rw [hR] at hrf
  have h:=ATGPaperIIIModEntail.rect_bound (D+1) (row*8+f) (R*8-1) v (by omega) (by omega)
  have hR' : R*8-1+1=R*8 := by omega
  rw [hR'] at h
  exact h

theorem tableAddr_total {D R j : Nat} (hj : j<R*8*(D+1)) :
    ∃ r<R,∃ f<8,∃ v≤D,j=tableAddr D r f v := by
  let q:=j/(D+1)
  let v:=j%(D+1)
  have h1:=divmod_rect j (D+1) (by omega)
  have h2:=div_lt_bound (by omega : 0<D+1) hj
  change q<R*8 at h2
  have h3:=divmod_rect q 8 (by omega)
  have h4:=div_lt_bound (by omega : 0<8) h2
  refine ⟨q/8,h4,q%8,h3.2,v,by have:=h1.2;omega,?_⟩
  unfold tableAddr
  rw [←h3.1]
  exact h1.1

/-- Every physical bit of the actual fixed-record table, including marker
and out-of-range addresses, has precisely the earlier acquisition formula's
interpretation. Assumed record capacity is explicit (and can be chosen
uniformly from a bound on the finite row records). -/
theorem tableCoordinate_exact (W B d D L j : Nat) (e : Expr) (hw : Well W B d e)
    (hL : ∀ row<rows B d,(clauseTokens (selectedRow W B d D row e).clause).length+6≤L) :
    TableCoordinate W B d D L j e ↔ bitAt (tableWire D (selectedTable W B d D L e)) j := by
  let ds:=selectedTable W B d D L e
  have hlen : (tableWire D ds).length=rows B d*8*(D+1)+1 := by rw [tableWire_length,selectedTable_length]
  have hm : bitAt (tableWire D ds) (rows B d*8*(D+1)) := by
    have h:=tableWire_marker D ds
    rw [selectedTable_length] at h
    exact h
  constructor
  · rintro (h|⟨r,hr,f,hf,v,hv,he,hR⟩)
    · exact h.symm ▸ hm
    · rw [he]
      exact (rowField_physical W B d D L r f v e hw hr (by omega) hv (hL r hr)).mp hR
  · intro hbit
    by_cases he : j=rows B d*8*(D+1)
    · exact Or.inl he
    · have hj : j<(tableWire D ds).length := by
        by_cases hj : j<(tableWire D ds).length
        · exact hj
        · change (tableWire D ds).getD j false=true at hbit
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)] at hbit
          contradiction
      have hj' : j<rows B d*8*(D+1) := by omega
      obtain ⟨r,hr,f,hf,v,hv,he⟩:=tableAddr_total hj'
      exact Or.inr ⟨r,hr,f,by omega,v,hv,he,(rowField_physical W B d D L r f v e hw hr hf hv (hL r hr)).mpr (he ▸ hbit)⟩

theorem nativeTable_physical (k : Kind) (n : NEnv listModel) (X F : Word)
    (hw : Well (n 5) (n 6) (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
          (expand X F (n 5) (fun i=>n (if i=0 then 1 else if i=1 then 2 else if i=2 then 3 else 4)) (PaperI.RankFormula.validNativeTraceFormula k)))
    (hL : ∀ row<rows (n 6) (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)),
      (clauseTokens (selectedRow (n 5) (n 6) (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)) (n 8) row
        (expand X F (n 5) (fun i=>n (if i=0 then 1 else if i=1 then 2 else if i=2 then 3 else 4)) (PaperI.RankFormula.validNativeTraceFormula k))).clause).length+6≤(show Nat from n 7)) :
    let e:=expand X F (n 5) (fun i=>n (if i=0 then 1 else if i=1 then 2 else if i=2 then 3 else 4)) (PaperI.RankFormula.validNativeTraceFormula k)
    Eval listModel n (traceStrings X [] F) (nativeTableFormula k) ↔
      bitAt (tableWire (n 8) (selectedTable (n 5) (n 6) (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)) (n 8) (n 7) e)) (n 0) := by
  dsimp only
  have h:=nativeTable_sem k n X F
  dsimp only at h
  rw [h]
  exact tableCoordinate_exact _ _ _ _ _ _ _ hw hL


theorem selectedRow_real (W B d D off j : Nat) (e : Expr)
    (ho : off<span B d) (hj : j<B+2) :
    selectedRow W B d D (off*(B+2)+j) e=selectedNode W B d D (W+off) j e := by
  let r:=off*(B+2)+j
  have hr : r<span B d*(B+2) := by
    have h := ATGPaperIIIModEntail.rect_bound (B+2) off (span B d-1) j (by omega) hj
    have he : span B d-1+1=span B d := by have:=span_pos B d;omega
    simpa [r,he] using h
  have hc:=divmod_rect r (B+2) (by omega)
  have ⟨hi,hj'⟩:=ATGPaperIIIModEntail.rect_unique (B+2) (r/(B+2)) off (r%(B+2)) j (by omega) hc.2 hj hc.1.symm
  change selectedRow W B d D r e=_
  unfold selectedRow
  rw [if_pos hr,hi,hj']

theorem selectedRow_root (W B d D : Nat) (e : Expr) :
    selectedRow W B d D (span B d*(B+2)) e=unitRecord (W+2) true := by simp [selectedRow]
theorem selectedRow_last (W B d D : Nat) (e : Expr) :
    selectedRow W B d D (span B d*(B+2)+1) e=pairRecord (W+span B d+1) true (W+span B d+1) false := by
  have h : ¬ span B d*(B+2)+1<span B d*(B+2) := by omega
  simp [selectedRow,h]

theorem selectedCNF_sat (W B d D L : Nat) (e : Expr) (a : Nat→Bool) :
    CNFSat a (descriptorCNF (selectedTable W B d D L e)) ↔
      a 0=false ∧ a 1=false ∧ ∀ row<rows B d,ClauseSat a (selectedRow W B d D row e).clause := by
  rw [descriptorCNF,cnf_append,false_units_sat]
  constructor
  · rintro ⟨⟨h0,h1⟩,h⟩
    refine ⟨h0,h1,?_⟩
    intro row hr
    let q:=paddedDescriptor L (selectedRow W B d D row e)
    have hq : q∈selectedTable W B d D L e := by
      exact List.mem_ofFn.mpr ⟨⟨row,hr⟩,rfl⟩
    exact (pad_sat a _ _ _ h0 h1).mp (h _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
  · rintro ⟨h0,h1,h⟩
    refine ⟨⟨h0,h1⟩,?_⟩
    intro c hc
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hq
    exact (pad_sat a _ _ _ h0 h1).mpr (h i.val i.isLt)

theorem selectedCNF_canonical_sat (W B d D L : Nat) (e : Expr) (hw : Well W B d e)
    (hD : W+span B d≤D) (hB : B≤D) :
    (∃ a : Nat→Bool,CNFSat a (descriptorCNF (selectedTable W B d D L e))) ↔
      ∃ u : Nat→Bool,e.eval u=true := by
  rw [←acquired_slots_trace W B d e hw]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨h0,h1,hs⟩:=(selectedCNF_sat W B d D L e a).mp ha
    have hroot:=hs (span B d*(B+2)) (by unfold rows;omega)
    rw [selectedRow_root,unit_sat] at hroot
    refine ⟨a,h0,hroot,?_⟩
    intro y k x c s hg j hj
    have hb := spec_bounds W d (param B W y k x c s) e hw (Nat.le_refl W) hg
    obtain ⟨hy,hup,hk,hc,hx,hst⟩:=hb
    change W≤y at hy
    change y<W+span B d at hup
    let off:=y-W
    have ho : off<span B d := by omega
    have he : W+off=y := by omega
    have hr : off*(B+2)+j<rows B d := by
      have hh:=ATGPaperIIIModEntail.rect_bound (B+2) off (span B d-1) j (by omega) hj
      have he':span B d-1+1=span B d := by have:=span_pos B d;omega
      rw [he'] at hh
      unfold rows;omega
    have hrow:=hs _ hr
    rw [selectedRow_real W B d D off j e ho hj,he,selectedNode_active W B d D y j k x c s e hw hk (by change x≤W+span B d at hx;omega) (by change c≤B at hc;omega) (by change s≤span B d at hst;omega) hg] at hrow
    exact hrow
  · rintro ⟨a,h0,hroot,hs⟩
    let v : Nat→Bool:=fun i=>if i=1 then false else a i
    have hv0 : v 0=false := by simp [v,h0]
    have hv1 : v 1=false := by simp [v]
    have hvroot : v (W+2)=true := by simp [v,hroot,show W+2≠1 by omega]
    have hshift : (fun i=>v (i+2))=(fun i=>a (i+2)) := by funext i;simp [v,show i+2≠1 by omega]
    have hsat := (acquired_slots_exact W B d W e a (by omega) hw h0).mp hs
    have hvSat := (acquired_slots_exact W B d W e v (by omega) hw hv0).mpr (hshift.symm ▸ hsat)
    refine ⟨v,(selectedCNF_sat W B d D L e v).mpr ⟨hv0,hv1,?_⟩⟩
    intro row hr
    by_cases hb : row<span B d*(B+2)
    · have he:=divmod_rect row (B+2) (by omega)
      have ho:=div_lt_bound (by omega : 0<B+2) hb
      rw [he.1,selectedRow_real W B d D (row/(B+2)) (row%(B+2)) e ho he.2]
      by_cases hg : GateExists W B d D (W+row/(B+2)) e
      · obtain ⟨k,hk,x,hx,c,hc,s,hst,hg⟩:=hg
        rw [selectedNode_active W B d D _ _ k x c s e hw hk hx hc hst hg]
        exact hvSat _ _ _ _ _ hg _ he.2
      · simp [selectedNode,hg,idleRecord,unit_sat,hv0]
    · unfold rows at hr
      by_cases hh : row=span B d*(B+2)
      · rw [hh,selectedRow_root,unit_sat];exact hvroot
      · have he : row=span B d*(B+2)+1 := by omega
        rw [he,selectedRow_last,pair_sat]
        cases v (W+span B d+1) <;> simp


/-- The actual native parser accepts a satisfying assignment for the raw
CNF encoded by the selected descriptor table iff an actual packed trace
exists. This standard theorem uses a sufficiently large gate-field cap
and common fanout; the padding width can be arbitrary (the physical
coordinate theorem separately specifies its adequate capacity). -/
theorem assembled_native_sat {k : Kind} {C : Code} {X F : Word} {t B D L : Nat}
    (hp : parseMarked k X=some C)
    (hB : fanout (prefixExpr k C.q X F t)≤B)
    (hD : PaperI.PrefixBudget.nativePrefixSize k C.q F.length t+
      span B (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))≤D)
    (hBD : B≤D) :
    let W:=PaperI.PrefixBudget.nativePrefixSize k C.q F.length t
    let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
    let e:=prefixExpr k C.q X F t
    (∃ a : Word,RawParser.verify (encodeCNF (descriptorCNF (selectedTable W B d D L e))) (mark a)=true) ↔
      ∃ w : Word,checkPackedTrace k X (mark F) t w=true := by
  dsimp only
  let W:=PaperI.PrefixBudget.nativePrefixSize k C.q F.length t
  let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
  let e:=prefixExpr k C.q X F t
  have hw:=well_dimensions W B d e (expand_atoms _ _ _ _ _) hB (depth_expand _ _ _ _ _)
  rw [←native_sat_iff,selectedCNF_canonical_sat W B d D L e hw hD hBD,←acquired_slots_trace W B d e hw]
  exact acquired_native_trace hp hB

#print axioms stable_weaken
#print axioms stable_free
#print axioms stable_boundVar
#print axioms stable_N
#print axioms stable_zero
#print axioms stable_one
#print axioms stable_plus
#print axioms stable_times
#print axioms stable_succ
#print axioms stable_span
#print axioms shift_val
#print axioms val_boundVar
#print axioms eval_ex
#print axioms eval_conj
#print axioms eval_disj
#print axioms eval_neg
#print axioms eval_eqE
#print axioms eval_ltE
#print axioms eval_false
#print axioms eval_true
#print axioms val_plus
#print axioms val_times
#print axioms val_succ
#print axioms val_N
#print axioms val_zero
#print axioms val_one
#print axioms val_spanE
#print axioms val_free
#print axioms shift_stable
#print axioms stable_vals_2
#print axioms stable_vals_3
#print axioms stable_vals_4
#print axioms std_le
#print axioms recordField_sem
#print axioms fieldRaw_record
#print axioms fieldRaw_exact
#print axioms recRaw_exact
#print axioms slotField_sem
#print axioms spec_updateW
#print axioms spec_to_param
#print axioms gateRel_sem
#print axioms hasGate_sem
#print axioms nodeField_sem
#print axioms rowField_sem
#print axioms tableBit_sem
#print axioms nativeν_stable
#print axioms nativeTable_sem
#print axioms param_root_unique
#print axioms spec_child_inside
#print axioms not_root_child
#print axioms spec_unique
#print axioms selectedNode_active
#print axioms nodeField_selected
#print axioms divmod_rect
#print axioms div_lt_bound
#print axioms rowField_selected
#print axioms selectedTable_length
#print axioms selectedTable_get
#print axioms rowField_physical
#print axioms tableWire_length
#print axioms tableWire_marker
#print axioms tableAddr_inside
#print axioms tableAddr_total
#print axioms tableCoordinate_exact
#print axioms nativeTable_physical
#print axioms selectedRow_real
#print axioms selectedRow_root
#print axioms selectedRow_last
#print axioms selectedCNF_sat
#print axioms selectedCNF_canonical_sat
#print axioms assembled_native_sat

end PaperI.PrefixAssemble
