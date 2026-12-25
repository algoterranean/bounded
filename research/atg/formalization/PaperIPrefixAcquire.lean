import PaperIPrefixRecord

/-! Bounded syntax acquisition of the actual fixed-depth Tseitin gate tree.
Gate records are indexed by their reserved polynomial address, not a prefix count. -/
set_option linter.unusedSimpArgs false
namespace PaperI.PrefixAcquire
open ATG.TwoSorted ATG.PaperII PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord
open PaperI.TransitionProof

def C (n : Nat) := natTerm n
def A := NTerm.add
def M := NTerm.mul
def S (t : NTerm) := A t .one
def powT (t : NTerm) : Nat→NTerm
  | 0=>.one
  | d+1=>M (powT t d) t

def spanT (B : NTerm) (d : Nat) := powT (S B) d
def childT (B : NTerm) (d : Nat) (base i : NTerm) := A (S base) (M i (spanT B d))

def natV (b : Bool) : Nat := if b then 1 else 0

/-- The unknown trace length is a numeric parameter; no trace is needed to
compile the gate tree. Known raw strings retain their original indices. -/
def knownT (ν : Nat→NTerm) (W : NTerm) : NTerm→NTerm
  | .zero=>.zero
  | .one=>.one
  | .var i=>ν i
  | .add a b=>A (knownT ν W a) (knownT ν W b)
  | .mul a b=>M (knownT ν W a) (knownT ν W b)
  | .length i=>if i=1 then W else .length i

structure Env where
  ν : Nat→NTerm
  W : NTerm
  B : NTerm
  base : NTerm
  node : NTerm
  tag : NTerm
  arg : NTerm
  count : NTerm
  stride : NTerm

def Env.lift (e : Env) : Env :=
  let r:=renameTerm Nat.succ id
  ⟨fun i=>r (e.ν i),r e.W,r e.B,r e.base,r e.node,r e.tag,r e.arg,r e.count,r e.stride⟩

def Env.child (e : Env) (d : Nat) (i : NTerm) : Env :=
  {e with base:=childT e.B d e.base i}

def Env.boundChild (e : Env) (d : Nat) : Env :=
  let e':=e.lift
  {e'.child d (.var 0) with ν:=push (.var 0) e'.ν}

def Env.root (e : Env) (k x n s : NTerm) : Formula :=
  .and (.eq e.node e.base)
    (.and (.eq e.tag k) (.and (.eq e.arg x) (.and (.eq e.count n) (.eq e.stride s))))

def fixed (e : Env) (p : Formula) : Formula :=
  .or (.and p (e.root (.one) .zero .zero .zero))
      (.and (.not p) (e.root (.zero) .zero .zero .zero))

def leaf (e : Env) (p : Formula) : Formula :=
  match p with
  | .falsum=>e.root .zero .zero .zero .zero
  | .truth=>e.root .one .zero .zero .zero
  | .eq a b=>fixed e (.eq (knownT e.ν e.W a) (knownT e.ν e.W b))
  | .le a b=>fixed e (.le (knownT e.ν e.W a) (knownT e.ν e.W b))
  | .bit a j=>
    let t:=knownT e.ν e.W a
    if j=1 then .or (.and (V0.lt t e.W) (e.root (C 2) t .zero .zero))
      (.and (.not (V0.lt t e.W)) (e.root .zero .zero .zero .zero))
    else fixed e (.bit t j)
  | _=>e.root .zero .zero .zero .zero

def acquire : Nat→Env→Formula→Formula
  | 0,e,p=>leaf e p
  | d+1,e,p=>
    match p with
    | .not p=>.or (e.root (C 3) (childT e.B d e.base .zero) .zero .zero)
        (acquire d (e.child d .zero) p)
    | .and p q=>.or (e.root (C 4) (S e.base) (C 2) (spanT e.B d))
        (.or (acquire d (e.child d .zero) p) (acquire d (e.child d .one) q))
    | .or p q=>.or (e.root (C 5) (S e.base) (C 2) (spanT e.B d))
        (.or (acquire d (e.child d .zero) p) (acquire d (e.child d .one) q))
    | .implies p q=>.or (e.root (C 5) (S e.base) (C 2) (spanT e.B d))
        (.or (acquire d (e.child d .zero) (.not p)) (acquire d (e.child d .one) q))
    | .allLE b p=>.or (e.root (C 4) (S e.base) (S (knownT e.ν e.W b)) (spanT e.B d))
      (.someLE (knownT e.ν e.W b) (acquire d (e.boundChild d) p))
    | .someLE b p=>.or (e.root (C 5) (S e.base) (S (knownT e.ν e.W b)) (spanT e.B d))
      (.someLE (knownT e.ν e.W b) (acquire d (e.boundChild d) p))
    | _=>leaf e p

def NoSE : Formula→Bool
  | .strEq _ _=>false
  | .not p|.allLE _ p|.someLE _ p=>NoSE p
  | .and p q|.or p q|.implies p q=>NoSE p && NoSE q
  | _=>true

structure Params where
  ν : Nat→Nat
  W : Nat
  B : Nat
  base : Nat
  node : Nat
  tag : Nat
  arg : Nat
  count : Nat
  stride : Nat

def Env.val (e : Env) (n : NEnv listModel) (s : SEnv listModel) : Params :=
  let v:=evalTerm listModel n s
  ⟨fun i=>v (e.ν i),v e.W,v e.B,v e.base,v e.node,v e.tag,v e.arg,v e.count,v e.stride⟩

def Params.child (e : Params) (d i : Nat) : Params :=
  {e with base:=childBase e.B d e.base i}

def Params.boundChild (e : Params) (d i : Nat) : Params :=
  {e.child d i with ν:=push i e.ν}

def Params.root (e : Params) (k x n s : Nat) : Prop :=
  e.node=e.base ∧ e.tag=k ∧ e.arg=x ∧ e.count=n ∧ e.stride=s

theorem val_powT (t : NTerm) (d : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    evalTerm listModel n s (powT t d)=(show Nat from evalTerm listModel n s t)^d := by
  induction d <;> simp_all [powT,evalTerm,listModel,M,Nat.pow_succ]

theorem val_span (B : NTerm) (d : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    evalTerm listModel n s (spanT B d)=span (evalTerm listModel n s B) d := by
  rw [spanT,val_powT];rfl

theorem val_child (e : Env) (d : Nat) (i : NTerm) (n : NEnv listModel) (s : SEnv listModel) :
    (e.child d i).val n s=(e.val n s).child d (evalTerm listModel n s i) := by
  unfold Env.child Env.val Params.child childT childBase
  simp only [A,S,M,evalTerm,val_span]
  rfl

theorem val_lift (e : Env) (i : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    e.lift.val (push i n) s=e.val n s := by
  simp [Env.lift,Env.val,eval_renameTerm,Function.comp_def,push]

theorem val_boundChild (e : Env) (d i : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    (e.boundChild d).val (push i n) s=(e.val n s).boundChild d i := by
  have he:=val_child e.lift d (.var 0) (push i n) s
  have hl:=val_lift e i n s
  rw [hl] at he
  unfold Env.boundChild Params.boundChild
  unfold Env.val at he ⊢
  cases h : (e.lift.child d (.var 0)).val (push i n) s
  simp_all [Env.child,Params.child,Env.lift,evalTerm,listModel,eval_renameTerm,Function.comp_def,push]
  funext j
  cases j <;> simp [push,eval_renameTerm,Function.comp_def,evalTerm]

theorem knownT_exact (e : Env) (n : NEnv listModel) (X F : Word) (t : NTerm) :
    evalTerm listModel n (traceStrings X [] F) (knownT e.ν e.W t)=
    evalTerm listModel (e.val n (traceStrings X [] F)).ν
      (unknownStrings X F (e.val n (traceStrings X [] F)).W) t := by
  induction t <;> simp_all [knownT,Env.val,evalTerm,listModel,A,M,unknownStrings,traceStrings]
  split <;> simp_all [evalTerm,traceStrings]

theorem root_exact (e : Env) (k x c r : NTerm) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (e.root k x c r) ↔
    (e.val n s).root (evalTerm listModel n s k) (evalTerm listModel n s x)
      (evalTerm listModel n s c) (evalTerm listModel n s r) := Iff.rfl

theorem fixed_exact (e : Env) (p : Formula) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (fixed e p) ↔
      (Eval listModel n s p ∧ (e.val n s).root 1 0 0 0) ∨
      (¬Eval listModel n s p ∧ (e.val n s).root 0 0 0 0) := by
  simp only [fixed,Eval,root_exact,evalTerm]
  rfl

/-- Actual gate tree node descriptor, including the stride of a
nonempty or empty unbounded fan-in child progression. -/
def spec : Nat→Params→Expr→Prop
  | _,e,.atom i=>e.root 2 i 0 0
  | _,e,.constant b=>e.root (natV b) 0 0 0
  | 0,e,_=>e.root 0 0 0 0
  | d+1,e,.not p=>e.root 3 (childBase e.B d e.base 0) 0 0 ∨ spec d (e.child d 0) p
  | d+1,e,.all n ps=>e.root 4 (e.base+1) n (span e.B d) ∨ ∃ i:Fin n,spec d (e.child d i.val) (ps i)
  | d+1,e,.any n ps=>e.root 5 (e.base+1) n (span e.B d) ∨ ∃ i:Fin n,spec d (e.child d i.val) (ps i)

theorem spec_const (d : Nat) (e : Params) (b : Bool) :
    spec d e (.constant b)=e.root (natV b) 0 0 0 := by cases d <;> rfl
theorem spec_atom (d : Nat) (e : Params) (i : Nat) :
    spec d e (.atom i)=e.root 2 i 0 0 := by cases d <;> rfl

theorem leaf_exact (e : Env) (n : NEnv listModel) (X F : Word) (p : Formula)
    (h : NoSE p=true) :
    Eval listModel n (traceStrings X [] F) (leaf e p) ↔
      spec 0 (e.val n (traceStrings X [] F)) (expand X F (e.val n (traceStrings X [] F)).W (e.val n (traceStrings X [] F)).ν p) := by
  classical
  cases p with
  | falsum | truth => rfl
  | eq a b =>
    rw [leaf,fixed_exact,expand]
    simp only [Eval,knownT_exact,spec,natV,decide_eq_true_eq]
    split <;> simp_all
  | le a b =>
    rw [leaf,fixed_exact,expand]
    simp only [Eval,knownT_exact,spec,natV,decide_eq_true_eq]
    split <;> simp_all [listModel] <;> omega
  | bit a j =>
    rw [leaf,expand,bitExpr]
    by_cases hj : j=1
    · subst j
      let g:=e.val n (traceStrings X [] F)
      let t : Nat:=evalTerm listModel g.ν (unknownStrings X F g.W) a
      simp only [if_pos True.intro,Eval,root_exact,knownT_exact,V0.lt,eval_natTerm,C]
      change ((t≤g.W ∧ t≠g.W) ∧ g.root 2 t 0 0) ∨
          (¬(t≤g.W ∧ t≠g.W) ∧ g.root 0 0 0 0) ↔
          spec 0 g (if t<g.W then .atom t else .constant false)
      rw [←Nat.lt_iff_le_and_ne]
      by_cases ht : t<g.W <;> simp [ht,spec,natV]
    · simp only [if_neg hj,fixed_exact,Eval,knownT_exact,spec,natV]
      have hh : unknownStrings X F (e.val n (traceStrings X [] F)).W j=traceStrings X [] F j := by simp [unknownStrings,traceStrings,hj]
      rw [hh]
      let g:=e.val n (traceStrings X [] F)
      let t : Nat:=evalTerm listModel g.ν (unknownStrings X F g.W) a
      let v := (traceStrings X [] F j).getD t false
      change (v=true ∧ g.root 1 0 0 0) ∨ (¬v=true ∧ g.root 0 0 0 0) ↔
        g.root (if v=true then 1 else 0) 0 0 0
      cases v <;> simp
  | strEq i j => simp [NoSE] at h
  | not p | and p q | or p q | implies p q | allLE b p | someLE b p => rfl


theorem fin_two (p : Fin 2→Prop) : (∃ i,p i) ↔ p 0 ∨ p 1 := by
  constructor
  · rintro ⟨i,h⟩
    have hi : i.val=0∨i.val=1 := by have := i.isLt;omega
    rcases hi with hi|hi
    · left; rwa [show i=(0:Fin 2) from Fin.ext hi] at h
    · right; rwa [show i=(1:Fin 2) from Fin.ext hi] at h
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem bounded_fin (k : Nat) (p : Nat→Prop) :
    (∃ i≤k,p i) ↔ ∃ i:Fin (k+1),p i.val := by
  constructor
  · rintro ⟨i,hi,hp⟩;exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,hp⟩
  · rintro ⟨i,hp⟩;exact ⟨i.val,Nat.le_of_lt_succ i.isLt,hp⟩

theorem val_childT (e : Env) (d : Nat) (i : NTerm) (n : NEnv listModel) (s : SEnv listModel) :
    evalTerm listModel n s (childT e.B d e.base i)=
    childBase (e.val n s).B d (e.val n s).base (evalTerm listModel n s i) := by
  have h:=congrArg Params.base (val_child e d i n s)
  exact h

theorem spec_updateν (d : Nat) (e : Params) (ν : Nat→Nat) (p : Expr) :
    spec d {e with ν:=ν} p ↔ spec d e p := by
  induction d generalizing e p with
  | zero => cases p <;> rfl
  | succ d ih =>
    cases p with
    | atom i | constant b => rfl
    | not p =>
      simp only [spec,Params.root,Params.child]
      apply or_congr Iff.rfl
      exact ih {e with base:=childBase e.B d e.base 0} p
    | all n ps | any n ps =>
      simp only [spec,Params.root,Params.child]
      apply or_congr Iff.rfl
      exact exists_congr (fun i=>ih {e with base:=childBase e.B d e.base i.val} (ps i))

theorem spec_boundChild (d : Nat) (e : Params) (i : Nat) (p : Expr) :
    spec d (e.boundChild d i) p ↔ spec d (e.child d i) p :=
  spec_updateν d (e.child d i) (push i e.ν) p

set_option maxHeartbeats 4000000 in
theorem acquire_exact (d : Nat) (e : Env) (n : NEnv listModel) (X F : Word) (p : Formula)
    (h : NoSE p=true) :
    Eval listModel n (traceStrings X [] F) (acquire d e p) ↔
      spec d (e.val n (traceStrings X [] F)) (expand X F (e.val n (traceStrings X [] F)).W (e.val n (traceStrings X [] F)).ν p) := by
  induction d generalizing e n p with
  | zero => exact leaf_exact e n X F p h
  | succ d ih =>
    cases p with
    | falsum | truth => rfl
    | eq a b | le a b =>
      have hh:=leaf_exact e n X F _ h
      simpa only [acquire,expand,spec_const] using hh
    | strEq i j => simp [NoSE] at h
    | bit a j =>
      have hh:=leaf_exact e n X F _ h
      simp only [acquire]
      unfold expand bitExpr at hh ⊢
      split <;> rename_i hb
      · split <;> simp_all only [if_true,if_false,spec_atom,spec_const]
      · simp_all only [if_true,if_false,spec_const]
    | not p =>
      simp only [NoSE] at h
      simp only [acquire,expand,Eval,root_exact,C,eval_natTerm,val_childT,evalTerm,spec,ih _ _ _ h,val_child]
      rfl
    | and p q =>
      simp only [NoSE,Bool.and_eq_true] at h
      simp only [acquire,expand,Expr.conj,Eval,root_exact,C,eval_natTerm,val_span,evalTerm,S,A,spec,ih _ _ _ h.1,ih _ _ _ h.2,val_child,fin_two]
      rfl
    | or p q =>
      simp only [NoSE,Bool.and_eq_true] at h
      simp only [acquire,expand,Expr.disj,Eval,root_exact,C,eval_natTerm,val_span,evalTerm,S,A,spec,ih _ _ _ h.1,ih _ _ _ h.2,val_child,fin_two]
      rfl
    | implies p q =>
      simp only [NoSE,Bool.and_eq_true] at h
      have hn : NoSE (.not p)=true := h.1
      simp only [acquire,expand,Expr.disj,Eval,root_exact,C,eval_natTerm,val_span,evalTerm,S,A,spec,ih _ _ _ hn,ih _ _ _ h.2,val_child,fin_two]
      rfl
    | allLE b p =>
      simp only [NoSE] at h
      simp only [acquire,expand,Eval,root_exact,C,eval_natTerm,val_span,evalTerm,S,A,spec,knownT_exact,ih _ _ _ h,val_boundChild]
      apply or_congr Iff.rfl
      simp only [spec_boundChild]
      change (∃ x≤(show Nat from evalTerm listModel (e.val n (traceStrings X [] F)).ν (unknownStrings X F (e.val n (traceStrings X [] F)).W) b),
         spec d ((e.val n (traceStrings X [] F)).child d x)
          (expand X F (e.val n (traceStrings X [] F)).W (push x (e.val n (traceStrings X [] F)).ν) p)) ↔ _
      exact bounded_fin _ _
    | someLE b p =>
      simp only [NoSE] at h
      simp only [acquire,expand,Eval,root_exact,C,eval_natTerm,val_span,evalTerm,S,A,spec,knownT_exact,ih _ _ _ h,val_boundChild]
      apply or_congr Iff.rfl
      simp only [spec_boundChild]
      change (∃ x≤(show Nat from evalTerm listModel (e.val n (traceStrings X [] F)).ν (unknownStrings X F (e.val n (traceStrings X [] F)).W) b),
         spec d ((e.val n (traceStrings X [] F)).child d x)
          (expand X F (e.val n (traceStrings X [] F)).W (push x (e.val n (traceStrings X [] F)).ν) p)) ↔ _
      exact bounded_fin _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem native_NoSE (k : PaperI.Native.Kind) :
    NoSE (PaperI.RankFormula.validNativeTraceFormula k)=true := by
  cases k <;> decide


/-- Every gate contributes a fixed number of slots; unused slots are the
negative dummy unit. Names for actual gate/trace bits are shifted by two. -/
def unitRecord (y : Nat) (p : Bool) : Record := ⟨y,p,0,0,0,false⟩
def pairRecord (y : Nat) (p : Bool) (x : Nat) (q : Bool) : Record :=
  ⟨y,p,x,0,1,q⟩
def rangeRecord (y : Nat) (p : Bool) (x step n : Nat) (q : Bool) : Record :=
  ⟨y,p,x,step,n,q⟩
def idleRecord := unitRecord 0 false

def gateRecord (y k x n step j : Nat) : Record :=
  if k≤1 then if j=0 then unitRecord (y+2) (k==1) else idleRecord
  else if k≤3 then
    if j=0 then pairRecord (y+2) false (x+2) (k==2)
    else if j=1 then pairRecord (y+2) true (x+2) (k==3) else idleRecord
  else if k≤5 then
    if j<n then pairRecord (y+2) (k==5) (x+2+j*step) (k==4)
    else if j=n then rangeRecord (y+2) (k==4) (x+2) step n (k==5)
    else idleRecord
  else idleRecord

def gateFrom (k x n s : Nat) : Gate :=
  if k≤1 then .constant (k==1)
  else if k=2 then .copy x
  else if k=3 then .not x
  else if k=4 then .all (List.ofFn fun i:Fin n=>x+i.val*s)
  else .any (List.ofFn fun i:Fin n=>x+i.val*s)

theorem unit_clause_exact (y : Nat) (p : Bool) :
    (unitRecord y p).clause=[⟨y,p⟩] := by rfl
theorem pair_clause_exact (y : Nat) (p : Bool) (x : Nat) (q : Bool) :
    (pairRecord y p x q).clause=[⟨y,p⟩,⟨x,q⟩] := by rfl
theorem range_clause_exact (y : Nat) (p : Bool) (x s n : Nat) (q : Bool) :
    (rangeRecord y p x s n q).clause=⟨y,p⟩::List.ofFn (fun i:Fin n=>⟨x+i.val*s,q⟩) := by
  simp only [rangeRecord,Record.clause,List.cons.injEq,true_and]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem unit_sat (a : Nat→Bool) (y : Nat) (p : Bool) :
    ClauseSat a (unitRecord y p).clause ↔ a y=p := by
  rw [unit_clause_exact];simp [ClauseSat,LTrue]
theorem pair_sat (a : Nat→Bool) (y : Nat) (p : Bool) (x : Nat) (q : Bool) :
    ClauseSat a (pairRecord y p x q).clause ↔ a y=p ∨ a x=q := by
  rw [pair_clause_exact,clause_pair];rfl
theorem range_sat (a : Nat→Bool) (y : Nat) (p : Bool) (x s n : Nat) (q : Bool) :
    ClauseSat a (rangeRecord y p x s n q).clause ↔ a y=p ∨ ∃ i<n,a (x+i*s)=q := by
  rw [range_clause_exact,clause_cons]
  simp only [LTrue,ClauseSat,List.mem_ofFn]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨l,⟨i,rfl⟩,h⟩
    exact ⟨i.val,i.isLt,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨_,⟨⟨i,hi⟩,rfl⟩,h⟩

theorem slots_single (B : Nat) (P Q : Prop) (hq : Q) :
    (∀ j<B+2,if j=0 then P else Q) ↔ P := by
  constructor
  · intro h;simpa using h 0 (by omega)
  · intro h j hj;split <;> assumption
theorem slots_pair (B : Nat) (P R Q : Prop) (hq : Q) :
    (∀ j<B+2,if j=0 then P else if j=1 then R else Q) ↔ P∧R := by
  constructor
  · intro h;exact ⟨by simpa using h 0 (by omega),by simpa using h 1 (by omega)⟩
  · rintro ⟨hp,hr⟩ j hj
    split <;> try assumption
    split <;> assumption
theorem slots_range (B n : Nat) (P : Nat→Prop) (R Q : Prop) (hn : n≤B) (hq : Q) :
    (∀ j<B+2,if j<n then P j else if j=n then R else Q) ↔ (∀ j<n,P j)∧R := by
  constructor
  · intro h
    refine ⟨fun j hj=>?_,?_⟩
    · simpa [hj] using h j (by omega)
    · simpa using h n (by omega)
  · rintro ⟨hp,hr⟩ j hj
    split
    · exact hp j (by assumption)
    · split <;> assumption

theorem gate_record_cnf (a : Nat→Bool) (y k x n step B : Nat) (h0 : a 0=false) (hk : k≤5) (hn : n≤B) :
    (∀ j<B+2,ClauseSat a (gateRecord y k x n step j).clause) ↔
      CNFSat (fun i=>a (i+2)) ((gateFrom k x n step).clauses y) := by
  have hjs : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
  rw [gate_clauses_exact]
  rcases hjs with h|h|h|h|h|h <;> subst k
  · simp only [gateRecord,gateFrom,Nat.reduceLeDiff,ite_true,Gate.value]
    simp only [show (0==1)=false from rfl]
    have he : ∀ j,ClauseSat a (if j=0 then unitRecord (y+2) false else idleRecord).clause ↔
      (if j=0 then a (y+2)=false else a 0=false) := by intro j;split <;> simp [*,idleRecord,unit_sat]
    simp only [he]
    exact slots_single B _ _ h0
  · simp only [gateRecord,gateFrom,Nat.reduceLeDiff,ite_true,Gate.value]
    simp only [show (1==1)=true from rfl]
    have he : ∀ j,ClauseSat a (if j=0 then unitRecord (y+2) true else idleRecord).clause ↔
      (if j=0 then a (y+2)=true else a 0=false) := by intro j;split <;> simp [*,idleRecord,unit_sat]
    simp only [he]
    exact slots_single B _ _ h0
  · simp [gateRecord,gateFrom,Gate.value]
    have he : ∀ j,ClauseSat a (if j=0 then pairRecord (y+2) false (x+2) true else if j=1 then pairRecord (y+2) true (x+2) false else idleRecord).clause ↔
      (if j=0 then a (y+2)=false∨a (x+2)=true else if j=1 then a (y+2)=true∨a (x+2)=false else a 0=false) := by
      intro j;by_cases hj : j=0 <;> by_cases hj1 : j=1 <;> simp [hj,hj1,idleRecord,unit_sat,pair_sat]
    simp only [he]
    rw [slots_pair B _ _ _ h0]
    cases a (y+2) <;> cases a (x+2) <;> simp
  · simp [gateRecord,gateFrom,Gate.value]
    have he : ∀ j,ClauseSat a (if j=0 then pairRecord (y+2) false (x+2) false else if j=1 then pairRecord (y+2) true (x+2) true else idleRecord).clause ↔
      (if j=0 then a (y+2)=false∨a (x+2)=false else if j=1 then a (y+2)=true∨a (x+2)=true else a 0=false) := by
      intro j;by_cases hj : j=0 <;> by_cases hj1 : j=1 <;> simp [hj,hj1,idleRecord,unit_sat,pair_sat]
    simp only [he]
    rw [slots_pair B _ _ _ h0]
    cases a (y+2) <;> cases a (x+2) <;> simp
  · simp [gateRecord,gateFrom,gate_all_ofFn]
    have he : ∀ j,ClauseSat a (if j<n then pairRecord (y+2) false (x+2+j*step) true else if j=n then rangeRecord (y+2) true (x+2) step n false else idleRecord).clause ↔
      (if j<n then a (y+2)=false∨a (x+2+j*step)=true else if j=n then a (y+2)=true∨∃ i<n,a (x+2+i*step)=false else a 0=false) := by
      intro j;by_cases hj : j<n <;> by_cases hj1 : j=n <;> simp [hj,hj1,idleRecord,unit_sat,pair_sat,range_sat]
    simp only [he]
    rw [slots_range B n _ _ _ hn h0]
    have hindex : ∀ j, x+2+j*step=x+j*step+2 := by intro j;omega
    simp only [hindex]
    cases hy : a (y+2) <;> simp [List.all_eq_true,List.mem_ofFn,hy]
    · constructor
      · rintro ⟨i,hi,hb⟩;exact ⟨⟨i,hi⟩,hb⟩
      · rintro ⟨i,hi⟩;exact ⟨i.val,i.isLt,hi⟩
    · constructor
      · intro h i;exact h i.val i.isLt
      · intro h i hi;exact h ⟨i,hi⟩
  · simp [gateRecord,gateFrom,gate_any_ofFn]
    have he : ∀ j,ClauseSat a (if j<n then pairRecord (y+2) true (x+2+j*step) false else if j=n then rangeRecord (y+2) false (x+2) step n true else idleRecord).clause ↔
      (if j<n then a (y+2)=true∨a (x+2+j*step)=false else if j=n then a (y+2)=false∨∃ i<n,a (x+2+i*step)=true else a 0=false) := by
      intro j;by_cases hj : j<n <;> by_cases hj1 : j=n <;> simp [hj,hj1,idleRecord,unit_sat,pair_sat,range_sat]
    simp only [he]
    rw [slots_range B n _ _ _ hn h0]
    have hindex : ∀ j, x+2+j*step=x+j*step+2 := by intro j;omega
    simp only [hindex]
    cases hy : a (y+2) <;> simp [List.any_eq_true,List.mem_ofFn,hy]
    · constructor
      · intro h i;exact h i.val i.isLt
      · intro h i hi;exact h ⟨i,hi⟩
    · constructor
      · rintro ⟨i,hi,hp⟩;exact ⟨⟨i,hi⟩,hp⟩
      · rintro ⟨i,hi⟩;exact ⟨i.val,i.isLt,hi⟩


/-! Actual acquisition of descriptor-table bits using bounded formulas
and finite gate fields. Only raw E,F and numeric sizes are accessed. -/

def nPow (a : E) (d : Nat) : E := fun z=>powT (a z) d
def spanE (B : E) (d : Nat) : E := nPow (succ B) d

def gateRel (d : Nat) (p : Formula) (ν : Nat→E)
    (W B base node tag arg count stride : E) : P :=
  fun z=>acquire d ⟨fun i=>ν i z,W z,B z,base z,node z,tag z,arg z,count z,stride z⟩ p

/-- A relation querying the field of the actual canonical padded clause
record. The prefix sum is recovered by its exact doubled identity. -/
def recordFieldRel (L f v hn hp x step count pol : E) : P :=
  existsN L fun u=>conj (prefixRel x step count u)
    (existsN L fun a=>existsN (N 2) fun b=>
      conj (eq L (plus (plus (plus (plus (plus (N 5) hn) u) (times (N 3) a)) (times (N 4) b)) zero))
        (fixedOr [
          conj (eq f zero) (eq v hn),conj (eq f one) (eq v hp),
          conj (eq f (N 2)) (eq v x),conj (eq f (N 3)) (eq v step),
          conj (eq f (N 4)) (eq v count),conj (eq f (N 5)) (eq v pol),
          conj (eq f (N 6)) (eq v a),conj (eq f (N 7)) (eq v b)]))

def unitFieldRel (L f v hn hp : E) : P :=
  recordFieldRel L f v hn hp zero zero zero zero
def pairFieldRel (L f v hn hp x pol : E) : P :=
  recordFieldRel L f v hn hp x zero one pol
def idleFieldRel (L f v : E) : P := unitFieldRel L f v zero zero

/-- The slot's gate kind/polarity are literal standard finite tests,
not a search for any equivalent clause. -/
def slotFieldRel (L f v y tag x count stride j : E) : P :=
  let y':=plus y (N 2)
  let x':=plus x (N 2)
  let xx:=plus x' (times j stride)
  let u := idleFieldRel L f v
  fixedOr [
    conj (eq tag zero) (disj (conj (eq j zero) (unitFieldRel L f v y' zero)) (conj (NativeFormula.not (eq j zero)) u)),
    conj (eq tag one) (disj (conj (eq j zero) (unitFieldRel L f v y' one)) (conj (NativeFormula.not (eq j zero)) u)),
    conj (eq tag (N 2)) (fixedOr [
      conj (eq j zero) (pairFieldRel L f v y' zero x' one),
      conj (eq j one) (pairFieldRel L f v y' one x' zero),
      conj (lt one j) u]),
    conj (eq tag (N 3)) (fixedOr [
      conj (eq j zero) (pairFieldRel L f v y' zero x' zero),
      conj (eq j one) (pairFieldRel L f v y' one x' one),
      conj (lt one j) u]),
    conj (eq tag (N 4)) (fixedOr [
      conj (lt j count) (pairFieldRel L f v y' zero xx one),
      conj (eq j count) (recordFieldRel L f v y' one x' stride count zero),
      conj (lt count j) u]),
    conj (eq tag (N 5)) (fixedOr [
      conj (lt j count) (pairFieldRel L f v y' one xx zero),
      conj (eq j count) (recordFieldRel L f v y' zero x' stride count one),
      conj (lt count j) u])]

def hasGate (d : Nat) (p : Formula) (ν : Nat→E)
    (W B node D : E) (act : E→E→E→E→P) : P :=
  existsN (N 5) fun k=>existsN D fun x=>existsN D fun c=>existsN D fun s=>
    conj (gateRel d p ν W B W node k x c s) (act k x c s)

def realRows (_W B : E) (d : Nat) : E :=
  times (spanE B d) (plus B (N 2))

def tableRows (W B : E) (d : Nat) : E := plus (realRows W B d) (N 2)

def rowFieldRel (d : Nat) (p : Formula) (ν : Nat→E)
    (W B L D row f v : E) : P :=
  fixedOr [
    existsN (spanE B d) fun off=>conj (lt off (spanE B d))
      (existsN (succ B) fun j=>conj (eq row (plus (times off (plus B (N 2))) j))
        (let node:=plus W off
         disj (hasGate d p ν W B node D (fun k x c s=>slotFieldRel L f v node k x c s j))
           (conj (NativeFormula.not (hasGate d p ν W B node D (fun _ _ _ _=>fun _=>.truth)))
             (idleFieldRel L f v)))),
    conj (eq row (realRows W B d)) (unitFieldRel L f v (plus W (N 2)) one),
    conj (eq row (succ (realRows W B d)))
      (pairFieldRel L f v (plus (plus W (spanE B d)) one) one
                        (plus (plus W (spanE B d)) one) zero)]

def tableMarker (W B D : E) (d : Nat) : E :=
  times (times (tableRows W B d) (N 8)) (succ D)

def acquireBitRel (d : Nat) (p : Formula) (ν : Nat→E)
    (W B L D j : E) : P :=
  disj (eq j (tableMarker W B D d))
    (existsN (tableRows W B d) fun row=>conj (lt row (tableRows W B d))
      (existsN (N 7) fun f=>existsN D fun v=>
        conj (eq j (fieldAddr D row f v)) (rowFieldRel d p ν W B L D row f v)))

def nativeν (i : Nat) : E := if i=0 then free 1 else if i=1 then free 2 else if i=2 then free 3 else free 4

/-- Number parameters: 0=bit index,1=q,2=header width,3=n,4=t,
5=trace bit length,6=common fanout cap,7=fixed token record length,
8=field cap. Strings: raw machine 0, arbitrary unused 1, raw input 2. -/
def nativeTableFormula (k : PaperI.Native.Kind) : Formula :=
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  acquireBitRel (formulaDepth p) p nativeν (free 5) (free 6) (free 7) (free 8) (free 0) 0

def nativeTableMarker (k : PaperI.Native.Kind) : NTerm :=
  tableMarker (free 4) (free 5) (free 7) (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)) 0
def nativeTableBound (k : PaperI.Native.Kind) : NTerm :=
  .add (nativeTableMarker k) .one

/-- In *every literal V0 model* this syntax produces a represented gate
descriptor-table string of the exact specified marked physical length.
No unknown trace, auxiliary circuit or computational closure is assumed.
The coordinate truth condition is the actual gate acquisition formula. -/
theorem table_acquire_v0_exists (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (d : Nat) (p : Formula) (n : NEnv M) (s : SEnv M) :
    let mterm:=tableMarker (free 4) (free 5) (free 7) d 0
    let bound:=NTerm.add mterm .one
    let body:=acquireBitRel d p nativeν (free 5) (free 6) (free 7) (free 8) (free 0) 0
    ∃ z : M.Str, M.length z=evalTerm M n s bound ∧
      ∀ j, M.le j (evalTerm M n s bound) ∧ j≠evalTerm M n s bound →
        (M.bit j z ↔ Eval M (push j n) s body) := by
  dsimp only
  let mterm:=tableMarker (free 4) (free 5) (free 7) d 0
  let bound:=NTerm.add mterm .one
  let body:=acquireBitRel d p nativeν (free 5) (free 6) (free 7) (free 8) (free 0) 0
  change ∃ z : M.Str, M.length z=evalTerm M n s bound ∧
      ∀ j, M.le j (evalTerm M n s bound) ∧ j≠evalTerm M n s bound →
        (M.bit j z ↔ Eval M (push j n) s body)
  let F:=ATGPaperIIIV0Arith.basic_facts M H s
  let m:=evalTerm M n s mterm
  have he : evalTerm M n s bound=ATGPaperIIIV0Arith.suc M m := rfl
  obtain ⟨z,hlen,hbit⟩ := (V0.comp_semantics M body bound n s).mp
    (H _ (V0.Axiom.compOf bound body) n s)
  have hm : Eval M (push m n) s body := by
    unfold body acquireBitRel disj
    apply Or.inl
    have hpow : ∀ (a : M.Num) (d : Nat),evalTerm M (push a n) s (spanE (free 6) d 0)=evalTerm M n s (spanE (free 5) d 0) := by
      intro a d
      induction d with
      | zero=>rfl
      | succ d ih=>
        change M.mul (evalTerm M (push a n) s (spanE (free 6) d 0)) _ =
          M.mul (evalTerm M n s (spanE (free 5) d 0)) _
        rw [ih]
        rfl
    change m=evalTerm M (push m n) s (tableMarker (free 5) (free 6) (free 8) d 0)
    unfold m mterm
    simp only [tableMarker,tableRows,realRows,times,plus,evalTerm,mul,add]
    rw [hpow]
    rfl
  have hmle : M.le m (evalTerm M n s bound) ∧ m≠evalTerm M n s bound := by
    rw [he]
    exact (F.B11 m m).mp (ATGPaperIIIV0Arith.le_refl F m)
  have hmb := (hbit m hmle).mpr hm
  have hstrict := F.L1 m z hmb
  have hlow := ATGPaperIIIV0Arith.suc_le_of_strict F m (M.length z) hstrict
  exact ⟨z,F.B7 _ _ hlen (he.symm ▸ hlow),hbit⟩

set_option maxHeartbeats 4000000 in
theorem native_table_v0_exists (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (k : PaperI.Native.Kind) (n : NEnv M) (s : SEnv M) :
    ∃ z : M.Str, M.length z=evalTerm M n s (nativeTableBound k) ∧
      ∀ j, M.le j (evalTerm M n s (nativeTableBound k)) ∧ j≠evalTerm M n s (nativeTableBound k) →
        (M.bit j z ↔ Eval M (push j n) s (nativeTableFormula k)) :=
  table_acquire_v0_exists M H _ _ n s


def paddedDescriptor (L : Nat) (r : Record) : Descriptor :=
  let deficit:=L-(clauseTokens r.clause).length
  ⟨r,(fill deficit).1,(fill deficit).2⟩

theorem padded_desc_length (L : Nat) (r : Record) (hL : (clauseTokens r.clause).length+6≤L) :
    L=bodyEnd r+3*(paddedDescriptor L r).pad3+4*(paddedDescriptor L r).pad4+1 := by
  have hfill := (fill_exact (L-(clauseTokens r.clause).length) (by omega)).2
  dsimp [paddedDescriptor]
  rw [record_tokens_length] at hL hfill ⊢
  unfold bodyEnd
  omega

def recordFieldFormula : Formula :=
  recordFieldRel (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6) (free 7) (free 8) 0

def fieldEnv (L f v : Nat) (r : Record) : NEnv listModel :=
  fun j=>if j=0 then L else if j=1 then f else if j=2 then v else
    if j=3 then r.headName else if j=4 then natV r.headPositive else
    if j=5 then r.tailStart else if j=6 then r.tailStep else
    if j=7 then r.tailCount else natV r.tailPositive

def FieldLocal (L f v : Nat) (r : Record) : Prop :=
  ∃ u≤L, 2*u+r.tailStep*r.tailCount=2*(r.tailCount*(r.tailStart+3))+r.tailStep*(r.tailCount*r.tailCount) ∧
  ∃ a≤L,∃ b≤2,L=5+r.headName+u+3*a+4*b ∧
      (f=0 ∧ v=r.headName ∨ f=1 ∧ v=natV r.headPositive ∨
       f=2 ∧ v=r.tailStart ∨ f=3 ∧ v=r.tailStep ∨ f=4 ∧ v=r.tailCount ∨
       f=5 ∧ v=natV r.tailPositive ∨ f=6 ∧ v=a ∨ f=7 ∧ v=b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem field_formula_local (L f v : Nat) (r : Record) (s : SEnv listModel) :
    Eval listModel (fieldEnv L f v r) s recordFieldFormula ↔ FieldLocal L f v r := by
  simp [recordFieldFormula,recordFieldRel,fieldEnv,FieldLocal,prefixRel,fixedOr,
    N,plus,times,conj,disj,free,zero,one,eq,existsN,numeral,NativeFormula.and,NativeFormula.or,
    add,mul,Eval,evalTerm,listModel,push,eval_natTerm_expanded]

theorem field_cases (r : Record) (a b f v : Nat) (hf : f<8) :
    (f=0 ∧ v=r.headName ∨ f=1 ∧ v=natV r.headPositive ∨
       f=2 ∧ v=r.tailStart ∨ f=3 ∧ v=r.tailStep ∨ f=4 ∧ v=r.tailCount ∨
       f=5 ∧ v=natV r.tailPositive ∨ f=6 ∧ v=a ∨ f=7 ∧ v=b) ↔
       v=(Descriptor.mk r a b).field f := by
  have h : f=0∨f=1∨f=2∨f=3∨f=4∨f=5∨f=6∨f=7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst f <;> simp [Descriptor.field,natV]

/-- Every descriptor field is exactly the canonical one of the literal
clause and false-literal padding; no nonuniform padding choice. -/
theorem field_formula_exact (L f v : Nat) (r : Record) (s : SEnv listModel)
    (hf : f<8) (hL : (clauseTokens r.clause).length+6≤L) :
    Eval listModel (fieldEnv L f v r) s recordFieldFormula ↔ v=(paddedDescriptor L r).field f := by
  rw [field_formula_local]
  let u:=tailPrefix r.tailStart r.tailStep r.tailCount
  let a:=(paddedDescriptor L r).pad3
  let b:=(paddedDescriptor L r).pad4
  have hp := padded_desc_length L r hL
  change L=bodyEnd r+3*a+4*b+1 at hp
  have hu : L=5+r.headName+u+3*a+4*b := by unfold u bodyEnd at *;omega
  have hb : b<3 := (fill_exact (L-(clauseTokens r.clause).length) (by omega)).1
  constructor
  · rintro ⟨t,ht,he,a',ha',b',hb',hL',hfield⟩
    have htu : t=u := (prefix_double_exact r.tailStart r.tailStep r.tailCount t).mp he
    subst t
    have heq : 3*a+4*b=3*a'+4*b' := by omega
    obtain ⟨ha,hb'⟩ := pad_counts_unique rfl heq.symm hb (by omega : b'<3)
    subst a';subst b'
    exact (field_cases r a b f v hf).mp hfield
  · intro hv
    refine ⟨u,by omega,(prefix_double_exact _ _ _ _).mpr rfl,a,by omega,b,by omega,hu,?_⟩
    exact (field_cases r a b f v hf).mpr hv


/-! Acquired gates are the exact gates of the existing actual Tseitin
compiler. This checks all gate slots, not just the root. -/
def param (B base y k x c s : Nat) : Params := ⟨fun _=>0,0,B,base,y,k,x,c,s⟩

def GateCheck (B d base : Nat) (e : Expr) (a : Nat→Bool) : Prop :=
  ∀ y k x c s,spec d (param B base y k x c s) e→CNFSat a ((gateFrom k x c s).clauses y)

theorem gateCheck_root (B base k x c s : Nat) (a : Nat→Bool) :
    (∀ y k' x' c' s',(param B base y k' x' c' s').root k x c s→
      CNFSat a ((gateFrom k' x' c' s').clauses y)) ↔ CNFSat a ((gateFrom k x c s).clauses base) := by
  constructor
  · intro h;exact h base k x c s ⟨rfl,rfl,rfl,rfl,rfl⟩
  · intro h y k' x' c' s' he
    rcases he with ⟨hy,hk,hx,hc,hs⟩
    simp only [param] at hy hk hx hc hs
    subst y;subst k';subst x';subst c';subst s';exact h

theorem gateCheck_split (A : Nat→Nat→Nat→Nat→Nat→Prop) (B : Nat→Nat→Nat→Nat→Nat→Prop) (a : Nat→Bool) :
    (∀ y k x c s,A y k x c s ∨ B y k x c s→CNFSat a ((gateFrom k x c s).clauses y)) ↔
      (∀ y k x c s,A y k x c s→CNFSat a ((gateFrom k x c s).clauses y)) ∧
      (∀ y k x c s,B y k x c s→CNFSat a ((gateFrom k x c s).clauses y)) := by
  constructor
  · intro h;exact ⟨fun y k x c s he=>h y k x c s (Or.inl he),fun y k x c s he=>h y k x c s (Or.inr he)⟩
  · rintro ⟨hA,hB⟩ y k x c s (ha|hb)
    · exact hA y k x c s ha
    · exact hB y k x c s hb

theorem gateCheck_children {n : Nat} (P : Fin n→Nat→Nat→Nat→Nat→Nat→Prop) (a : Nat→Bool) :
    (∀ y k x c s,(∃ i,P i y k x c s)→CNFSat a ((gateFrom k x c s).clauses y)) ↔
      ∀ i y k x c s,P i y k x c s→CNFSat a ((gateFrom k x c s).clauses y) := by
  constructor
  · intro h i y k x c s hp;exact h y k x c s ⟨i,hp⟩
  · rintro h y k x c s ⟨i,hi⟩;exact h i y k x c s hi

theorem param_child (B base y k x c s d i : Nat) :
    (param B base y k x c s).child d i=param B (childBase B d base i) y k x c s := rfl

theorem gate_from_const (b : Bool) : gateFrom (natV b) 0 0 0=Gate.constant b := by cases b <;> rfl
theorem gate_from_all (B d base n : Nat) :
    gateFrom 4 (base+1) n (span B d)=Gate.all (List.ofFn fun i:Fin n=>childBase B d base i.val) := by
  rfl
theorem gate_from_any (B d base n : Nat) :
    gateFrom 5 (base+1) n (span B d)=Gate.any (List.ofFn fun i:Fin n=>childBase B d base i.val) := by
  rfl

theorem gateCheck_compile (B d base : Nat) (e : Expr) (a : Nat→Bool) :
    GateCheck B d base e a ↔ CNFSat a (compile B d base e) := by
  induction d generalizing base e with
  | zero =>
    cases e <;> simp only [GateCheck,spec,compile,gateCheck_root,gate_from_const] <;> rfl
  | succ d ih =>
    cases e with
    | atom i | constant b =>
      simp only [GateCheck,spec,compile,gateCheck_root,gate_from_const] <;> rfl
    | not p=>
      simp only [GateCheck,spec,compile,param,Params.root,Params.child] 
      -- use the explicit root/child predicate with the same fields.
      change (∀ y k x c s,(param B base y k x c s).root 3 (childBase B d base 0) 0 0 ∨
        spec d (param B (childBase B d base 0) y k x c s) p→_) ↔ _
      rw [gateCheck_split,gateCheck_root,cnf_append]
      exact and_congr Iff.rfl (ih _ _)
    | all n ps =>
      simp only [GateCheck,spec,compile,param_child]
      change (∀ y k x c s,(param B base y k x c s).root 4 (base+1) n (span B d) ∨
        (∃ i:Fin n,spec d (param B (childBase B d base i.val) y k x c s) (ps i))→_) ↔ _
      rw [gateCheck_split,gateCheck_root,gate_from_all,gateCheck_children,cnf_append,cnf_flatten_ofFn]
      apply and_congr Iff.rfl
      exact forall_congr' (fun i=>ih _ _)
    | any n ps =>
      simp only [GateCheck,spec,compile,param_child]
      change (∀ y k x c s,(param B base y k x c s).root 5 (base+1) n (span B d) ∨
        (∃ i:Fin n,spec d (param B (childBase B d base i.val) y k x c s) (ps i))→_) ↔ _
      rw [gateCheck_split,gateCheck_root,gate_from_any,gateCheck_children,cnf_append,cnf_flatten_ofFn]
      apply and_congr Iff.rfl
      exact forall_congr' (fun i=>ih _ _)


theorem span_mono_step (B d : Nat) : span B d≤span B (d+1) := by
  unfold span
  rw [Nat.pow_succ]
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- Every active gate queried by acquisition lies in its reserved interval.
Its finite tag, fan-in, source and stride fit a common numeric bound.
Even empty AND and OR carry a well-defined arithmetic child stride. -/
theorem spec_bounds (W d : Nat) (g : Params) (e : Expr) (hw : Well W g.B d e) (hW : W≤g.base)
    (hs : spec d g e) :
    g.base≤g.node ∧ g.node<g.base+span g.B d ∧ g.tag≤5 ∧ g.count≤g.B ∧
      g.arg≤g.base+span g.B d ∧ g.stride≤span g.B d := by
  have hp := span_pos g.B d
  induction d generalizing g e with
  | zero =>
    cases e with
    | constant b=>
      rcases hs with ⟨hy,hk,hx,hc,hr⟩
      unfold natV at hk
      cases b <;> simp_all <;> omega
    | atom i=>
      rcases hs with ⟨hy,hk,hx,hc,hr⟩
      exact ⟨by omega,by omega,by omega,by omega,by have hi : i<W := hw;omega,by omega⟩
    | not p | all n ps | any n ps => simp [Well] at hw
  | succ d ih =>
    have hm:=span_mono_step g.B d
    cases e with
    | constant b=>
      rcases hs with ⟨hy,hk,hx,hc,hr⟩
      unfold natV at hk
      cases b <;> simp_all <;> omega
    | atom i=>
      rcases hs with ⟨hy,hk,hx,hc,hr⟩
      exact ⟨by omega,by omega,by omega,by omega,by have hi : i<W := hw;omega,by omega⟩
    | not p =>
      rcases hs with hs|hs
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        unfold childBase at hx
        simp only [Nat.zero_mul,Nat.add_zero] at hx
        exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      · have hlo:=child_lo g.B d g.base 0
        have hhi := child_hi (B:=g.B) (d:=d) (base:=g.base) (j:=0) (by have := hw.1;omega)
        have hh:=ih (g.child d 0) p hw.2 (by change W≤childBase g.B d g.base 0;omega) hs (span_pos _ _)
        simp only [Params.child] at hh
        rcases hh with ⟨hl,hu,hk,hc,ha,hr⟩
        exact ⟨by omega,by omega,hk,hc,by omega,by omega⟩
    | all n ps | any n ps =>
      rcases hs with hs|⟨i,hs⟩
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        have hn:=hw.1
        exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
      · have hlo:=child_lo g.B d g.base i.val
        have hhi := child_hi (B:=g.B) (d:=d) (base:=g.base) (j:=i.val) (by have := hw.1;have := i.isLt;omega)
        have hh:=ih (g.child d i.val) (ps i) (hw.2 i) (by change W≤childBase g.B d g.base i.val;omega) hs (span_pos _ _)
        simp only [Params.child] at hh
        rcases hh with ⟨hl,hu,hk,hc,ha,hr⟩
        exact ⟨by omega,by omega,hk,hc,by omega,by omega⟩


theorem acquired_slots_exact (W B d base : Nat) (e : Expr) (a : Nat→Bool)
    (hW : W≤base) (hw : Well W B d e) (h0 : a 0=false) :
    (∀ y k x c s,spec d (param B base y k x c s) e→
      ∀ j<B+2,ClauseSat a (gateRecord y k x c s j).clause) ↔
      CNFSat (fun i=>a (i+2)) (compile B d base e) := by
  rw [←gateCheck_compile]
  unfold GateCheck
  constructor
  · intro h y k x c s hs
    have hb := spec_bounds W d (param B base y k x c s) e hw hW hs
    exact (gate_record_cnf a y k x c s B h0 hb.2.2.1 hb.2.2.2.1).mp (h y k x c s hs)
  · intro h y k x c s hs
    have hb := spec_bounds W d (param B base y k x c s) e hw hW hs
    exact (gate_record_cnf a y k x c s B h0 hb.2.2.1 hb.2.2.2.1).mpr (h y k x c s hs)

theorem acquired_slots_trace (W B d : Nat) (e : Expr) (hw : Well W B d e) :
    (∃ a : Nat→Bool,a 0=false ∧ a (W+2)=true ∧
      (∀ y k x c s,spec d (param B W y k x c s) e→
        ∀ j<B+2,ClauseSat a (gateRecord y k x c s j).clause)) ↔
      ∃ u : Nat→Bool,e.eval u=true := by
  constructor
  · rintro ⟨a,h0,hr,hs⟩
    have hC := (acquired_slots_exact W B d W e a (by omega) hw h0).mp hs
    have he := compile_sound W B d W e (fun i=>a (i+2)) hw hC
    exact ⟨_,he.symm.trans hr⟩
  · rintro ⟨u,hu⟩
    obtain ⟨a,_,ha,hC⟩ := compile_complete W B d W e hw (by omega) u
    let v : Nat→Bool:=fun i=>if i<2 then false else a (i-2)
    have hv0 : v 0=false := rfl
    have hv : (fun i=>v (i+2))=a := by funext i;simp [v]
    have hs : CNFSat (fun i=>v (i+2)) (compile B d W e) := hv.symm ▸ hC
    refine ⟨v,hv0,?_,(acquired_slots_exact W B d W e v (by omega) hw hv0).mpr hs⟩
    simp [v,ha,hu]


/-- For legal marked native tables the fixed-slot gate constraints obtained
by acquisition have a satisfying assignment iff a genuine checked trace
exists. Fanout may be any common upper bound, rather than the exact
fanout of each prefix's expansion. -/
theorem acquired_native_trace {k : PaperI.Native.Kind} {C : PaperI.Native.Code} {X F : Word}
    {t B : Nat} (hp : PaperI.Native.parseMarked k X=some C)
    (hB : fanout (prefixExpr k C.q X F t)≤B) :
    let W:=PaperI.PrefixBudget.nativePrefixSize k C.q F.length t
    let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
    let e:=prefixExpr k C.q X F t
    (∃ a : Nat→Bool,a 0=false ∧ a (W+2)=true ∧
      (∀ y tag x c s,spec d (param B W y tag x c s) e→
        ∀ j<B+2,ClauseSat a (gateRecord y tag x c s j).clause)) ↔
      ∃ w : Word,PaperI.Native.checkPackedTrace k X (PaperI.Native.mark F) t w=true := by
  dsimp only
  let W:=PaperI.PrefixBudget.nativePrefixSize k C.q F.length t
  let d:=formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)
  let e:=prefixExpr k C.q X F t
  have hA : Atoms W e := expand_atoms _ _ _ _ _
  have hd : depth e≤d := depth_expand _ _ _ _ _
  have hw:=well_dimensions W B d e hA hB hd
  rw [acquired_slots_trace W B d e hw]
  have hf:=well_dimensions W (fanout e) (depth e) e hA (by omega) (by omega)
  rw [←rawCNF_iff W (fanout e) (depth e) e hf, native_sat_iff]
  exact prefix_cnf_actual hp

#print axioms val_powT
#print axioms val_span
#print axioms val_child
#print axioms val_lift
#print axioms val_boundChild
#print axioms knownT_exact
#print axioms root_exact
#print axioms fixed_exact
#print axioms spec_const
#print axioms spec_atom
#print axioms leaf_exact
#print axioms fin_two
#print axioms bounded_fin
#print axioms val_childT
#print axioms spec_updateν
#print axioms spec_boundChild
#print axioms acquire_exact
#print axioms native_NoSE
#print axioms unit_clause_exact
#print axioms pair_clause_exact
#print axioms range_clause_exact
#print axioms unit_sat
#print axioms pair_sat
#print axioms range_sat
#print axioms slots_single
#print axioms slots_pair
#print axioms slots_range
#print axioms gate_record_cnf
#print axioms table_acquire_v0_exists
#print axioms native_table_v0_exists
#print axioms padded_desc_length
#print axioms field_formula_local
#print axioms field_cases
#print axioms field_formula_exact
#print axioms gateCheck_root
#print axioms gateCheck_split
#print axioms gateCheck_children
#print axioms param_child
#print axioms gate_from_const
#print axioms gate_from_all
#print axioms gate_from_any
#print axioms gateCheck_compile
#print axioms span_mono_step
#print axioms spec_bounds
#print axioms acquired_slots_exact
#print axioms acquired_slots_trace
#print axioms acquired_native_trace

end PaperI.PrefixAcquire
