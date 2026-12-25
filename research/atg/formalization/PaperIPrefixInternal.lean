import PaperIPrefixAssemble
import PaperIIICNBare

/-! Model-relative fixed-depth native gate semantics. No finite standard
list or choice of a standard finite gate array is used in these theorems. -/
set_option linter.unusedSimpArgs false
namespace PaperI.PrefixInternal
open scoped Classical
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith

def mval (M : Model) (n : NEnv M) (s : SEnv M) (e : Env) : NEnv M :=
  fun i=>evalTerm M n s (e.ν i)

def mpow (M : Model) (a : M.Num) : Nat→M.Num
  | 0=>M.one
  | d+1=>M.mul (mpow M a d) a

def mspan (M : Model) (B : M.Num) (d : Nat) := mpow M (suc M B) d
def mchild (M : Model) (B : M.Num) (d : Nat) (base i : M.Num) :=
  M.add (suc M base) (M.mul i (mspan M B d))

structure MP (M : Model) where
  ν : NEnv M
  W : M.Num
  B : M.Num
  base : M.Num
  node : M.Num
  tag : M.Num
  arg : M.Num
  count : M.Num
  stride : M.Num

def evalEnv (M : Model) (e : Env) (n : NEnv M) (s : SEnv M) : MP M :=
  let v:=evalTerm M n s
  ⟨fun i=>v (e.ν i),v e.W,v e.B,v e.base,v e.node,v e.tag,v e.arg,v e.count,v e.stride⟩

def MP.child {M : Model} (g : MP M) (d : Nat) (i : M.Num) : MP M :=
  {g with base:=mchild M g.B d g.base i}
def MP.boundChild {M : Model} (g : MP M) (d : Nat) (i : M.Num) : MP M :=
  {g.child d i with ν:=push i g.ν}

def MP.root {M : Model} (g : MP M) (k x c r : M.Num) : Prop :=
  g.node=g.base ∧ g.tag=k ∧ g.arg=x ∧ g.count=c ∧ g.stride=r

theorem mval_C (M : Model) (n : NEnv M) (s : SEnv M) (i : Nat) :
    evalTerm M n s (C i)=nv M i := by
  induction i with
  | zero=>rfl
  | succ i ih=>change M.add (evalTerm M n s (C i)) M.one=nv M (i+1);rw [ih];rfl

theorem mpow_val (M : Model) (n : NEnv M) (s : SEnv M) (t : NTerm) (d : Nat) :
    evalTerm M n s (powT t d)=mpow M (evalTerm M n s t) d := by
  induction d with
  | zero=>rfl
  | succ d ih=>simp only [powT,PrefixAcquire.M,evalTerm,mpow,ih]

theorem mspan_val (M : Model) (n : NEnv M) (s : SEnv M) (t : NTerm) (d : Nat) :
    evalTerm M n s (spanT t d)=mspan M (evalTerm M n s t) d := by
  rw [spanT,mpow_val];rfl
theorem childT_val (M : Model) (n : NEnv M) (s : SEnv M) (e : Env) (d : Nat) (i : NTerm) :
    evalTerm M n s (childT e.B d e.base i)=mchild M (evalEnv M e n s).B d (evalEnv M e n s).base (evalTerm M n s i) := by
  unfold childT mchild
  simp only [A,S,PrefixAcquire.M,evalTerm,mspan_val]
  rfl

theorem env_child_val (M : Model) (e : Env) (n : NEnv M) (s : SEnv M) (d : Nat) (i : NTerm) :
    evalEnv M (e.child d i) n s=(evalEnv M e n s).child d (evalTerm M n s i) := by
  simp only [evalEnv,Env.child,MP.child,childT_val]

theorem env_lift_val (M : Model) (e : Env) (n : NEnv M) (s : SEnv M) (i : M.Num) :
    evalEnv M e.lift (push i n) s=evalEnv M e n s := by
  simp [evalEnv,Env.lift,eval_renameTerm,Function.comp_def,push]

theorem env_bound_val (M : Model) (e : Env) (n : NEnv M) (s : SEnv M) (d : Nat) (i : M.Num) :
    evalEnv M (e.boundChild d) (push i n) s=(evalEnv M e n s).boundChild d i := by
  have he:=env_child_val M e.lift (push i n) s d (.var 0)
  have hl:=env_lift_val M e n s i
  rw [hl] at he
  unfold Env.boundChild MP.boundChild
  unfold evalEnv at he ⊢
  cases h : evalEnv M (e.lift.child d (.var 0)) (push i n) s
  simp_all [Env.child,MP.child,Env.lift,evalTerm,eval_renameTerm,Function.comp_def,push]
  funext j
  cases j <;> simp [push,eval_renameTerm,Function.comp_def,evalTerm]

theorem mroot_exact (M : Model) (e : Env) (n : NEnv M) (s : SEnv M) (k x c r : NTerm) :
    Eval M n s (e.root k x c r) ↔
      (evalEnv M e n s).root (evalTerm M n s k) (evalTerm M n s x)
        (evalTerm M n s c) (evalTerm M n s r) := Iff.rfl

/-- Evaluate all numeric terms with unknown trace length replaced by the
supplied number W, including nonstandard model elements. -/
def mterm (M : Model) (ν : NEnv M) (W : M.Num) (s : SEnv M) : NTerm→M.Num
  | .var i=>ν i
  | .zero=>M.zero
  | .one=>M.one
  | .add a b=>M.add (mterm M ν W s a) (mterm M ν W s b)
  | .mul a b=>M.mul (mterm M ν W s a) (mterm M ν W s b)
  | .length i=>if i=1 then W else M.length (s i)

theorem mterm_val (M : Model) (e : Env) (n : NEnv M) (s : SEnv M) (t : NTerm) :
    evalTerm M n s (knownT e.ν e.W t)=mterm M (evalEnv M e n s).ν (evalEnv M e n s).W s t := by
  induction t <;> simp_all [knownT,mterm,evalEnv,evalTerm,A,PrefixAcquire.M]
  split <;> rfl

def replaceTrace (M : Model) (s : SEnv M) (W : M.Str) : SEnv M :=
  fun i=>if i=1 then W else s i

theorem mterm_trace (M : Model) (ν : NEnv M) (s : SEnv M) (W : M.Str) (t : NTerm) :
    mterm M ν (M.length W) s t=evalTerm M ν (replaceTrace M s W) t := by
  induction t <;> simp_all [mterm,replaceTrace,evalTerm]
  split <;> rfl

/-- A finite syntax tree of bounded branching over *model numbers*.
The branch extent is a model number, so a node may have nonstandard
many immediate children. -/
inductive Tree (M : Model) where
  | atom (i : M.Num)
  | constant (p : Prop)
  | not (e : Tree M)
  | all (c : M.Num) (es : M.Num→Tree M)
  | any (c : M.Num) (es : M.Num→Tree M)

def Tree.eval {M : Model} (u : M.Num→Prop) : Tree M→Prop
  | .atom i=>u i
  | .constant p=>p
  | .not e=>¬e.eval u
  | .all c es=>∀ i,strict M i c→(es i).eval u
  | .any c es=>∃ i,strict M i c∧(es i).eval u

noncomputable def Tree.conj {M : Model} (a b : Tree M) : Tree M :=
  .all (nv M 2) (fun i=>if i=M.zero then a else b)
noncomputable def Tree.disj {M : Model} (a b : Tree M) : Tree M :=
  .any (nv M 2) (fun i=>if i=M.zero then a else b)

/-- Excludes only string equality, verified absent from both native
formulas in the prior module. Formula depth and arities are actual. -/
noncomputable def expandM (M : Model) (ν : NEnv M) (W : M.Num) (s : SEnv M) : Formula→Tree M
  | .falsum=>.constant False
  | .truth=>.constant True
  | .eq a b=>.constant (mterm M ν W s a=mterm M ν W s b)
  | .le a b=>.constant (M.le (mterm M ν W s a) (mterm M ν W s b))
  | .strEq _ _=>.constant False
  | .bit a i=>
    let x:=mterm M ν W s a
    if i=1 then if strict M x W then .atom x else .constant False
    else .constant (M.bit x (s i))
  | .not p=>.not (expandM M ν W s p)
  | .and p q=>(expandM M ν W s p).conj (expandM M ν W s q)
  | .or p q=>(expandM M ν W s p).disj (expandM M ν W s q)
  | .implies p q=>(Tree.not (expandM M ν W s p)).disj (expandM M ν W s q)
  | .allLE t p=>.all (suc M (mterm M ν W s t)) (fun i=>expandM M (push i ν) W s p)
  | .someLE t p=>.any (suc M (mterm M ν W s t)) (fun i=>expandM M (push i ν) W s p)


section ModelArithmetic
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem nv_one : nv M 1=M.one := by
  change M.add M.zero M.one=M.one
  exact zero_add F H s _

theorem two_indices (i : M.Num) : strict M i (nv M 2) ↔ i=M.zero∨i=M.one := by
  constructor
  · intro h
    obtain ⟨k,hk,he⟩:=numeral_strict_exhaust F i 2 h
    have hcases : k=0∨k=1 := by omega
    rcases hcases with hk|hk
    · subst k;exact Or.inl he
    · subst k;exact Or.inr (he.trans (nv_one F H s))
  · rintro (rfl|rfl)
    · exact nv_strict F 0 2 (by decide)
    · rw [←nv_one F H s];exact nv_strict F 1 2 (by decide)

theorem one_ne_zero : M.one≠M.zero := by
  rw [←nv_one F H s]
  exact nv_ne F 1 0 (by decide)

theorem tree_conj_eval (a b : Tree M) (u : M.Num→Prop) :
    (a.conj b).eval u ↔ a.eval u∧b.eval u := by
  simp only [Tree.conj,Tree.eval,two_indices F H s]
  constructor
  · intro h
    have h0:=h M.zero (Or.inl rfl)
    have h1:=h M.one (Or.inr rfl)
    simp [one_ne_zero F H s] at h0 h1
    exact ⟨h0,h1⟩
  · rintro ⟨ha,hb⟩ i (rfl|rfl)
    · simp [ha]
    · simp [one_ne_zero F H s,hb]

theorem tree_disj_eval (a b : Tree M) (u : M.Num→Prop) :
    (a.disj b).eval u ↔ a.eval u∨b.eval u := by
  simp only [Tree.disj,Tree.eval,two_indices F H s]
  constructor
  · rintro ⟨i,(rfl|rfl),h⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa [one_ne_zero F H s] using h)
  · rintro (ha|hb)
    · exact ⟨M.zero,Or.inl rfl,by simpa using ha⟩
    · exact ⟨M.one,Or.inr rfl,by simpa [one_ne_zero F H s] using hb⟩

/-- Actual formula truth is exactly the evaluation of its model-relative
bounded-depth expansion, with every unknown input atom read from the
supplied actual trace. This is an internal V0 result, not just the standard
list semantics. -/
theorem expandM_trace (ν : NEnv M) (W : M.Str) (p : Formula) (h : NoSE p=true) :
    (expandM M ν (M.length W) s p).eval (fun i=>M.bit i W) ↔
      Eval M ν (replaceTrace M s W) p := by
  induction p generalizing ν with
  | falsum|truth => rfl
  | eq a b|le a b=>simp only [expandM,Tree.eval,mterm_trace,Eval]
  | strEq i j=>simp [NoSE] at h
  | bit a i=>
    simp only [expandM,mterm_trace,Eval]
    by_cases hi : i=1
    · subst i
      simp only [if_true,replaceTrace]
      split
      · rfl
      · rename_i hbad
        exact ⟨False.elim,fun hb=>hbad (F.L1 _ _ hb)⟩
    · simp [hi,replaceTrace,Tree.eval]
  | not p ih=>simp only [NoSE] at h; simp only [expandM,Tree.eval,Eval,ih _ h]
  | and p q ihp ihq=>
    simp only [NoSE,Bool.and_eq_true] at h
    simp only [expandM,tree_conj_eval F H s,Eval,ihp _ h.1,ihq _ h.2]
  | or p q ihp ihq=>
    simp only [NoSE,Bool.and_eq_true] at h
    simp only [expandM,tree_disj_eval F H s,Eval,ihp _ h.1,ihq _ h.2]
  | implies p q ihp ihq=>
    simp only [NoSE,Bool.and_eq_true] at h
    simp only [expandM,tree_disj_eval F H s,Tree.eval,Eval,ihp _ h.1,ihq _ h.2]
    constructor
    · rintro (hn|hq) hp
      · exact False.elim (hn hp)
      · exact hq
    · intro h
      by_cases hp : Eval M ν (replaceTrace M s W) p
      · exact Or.inr (h hp)
      · exact Or.inl hp
  | allLE t p ih =>
    simp only [NoSE] at h
    simp only [expandM,Tree.eval,Eval,mterm_trace,←F.B11,ih _ h]
  | someLE t p ih=>
    simp only [NoSE] at h
    simp only [expandM,Tree.eval,Eval,mterm_trace,←F.B11,ih _ h]

end ModelArithmetic

def mspec {M : Model} : Nat→MP M→Tree M→Prop
  | _,g,.atom i=>g.root (nv M 2) i M.zero M.zero
  | _,g,.constant p=>(p∧g.root M.one M.zero M.zero M.zero)∨(¬p∧g.root M.zero M.zero M.zero M.zero)
  | 0,g,_=>g.root M.zero M.zero M.zero M.zero
  | d+1,g,.not p=>g.root (nv M 3) (mchild M g.B d g.base M.zero) M.zero M.zero ∨ mspec d (g.child d M.zero) p
  | d+1,g,.all c es=>g.root (nv M 4) (suc M g.base) c (mspan M g.B d) ∨
    ∃ i,strict M i c ∧ mspec d (g.child d i) (es i)
  | d+1,g,.any c es=>g.root (nv M 5) (suc M g.base) c (mspan M g.B d) ∨
    ∃ i,strict M i c ∧ mspec d (g.child d i) (es i)

theorem mspec_const {M : Model} (d : Nat) (g : MP M) (p : Prop) :
    mspec d g (.constant p)=((p∧g.root M.one M.zero M.zero M.zero)∨(¬p∧g.root M.zero M.zero M.zero M.zero)) := by cases d <;> rfl
theorem mspec_atom {M : Model} (d : Nat) (g : MP M) (i : M.Num) :
    mspec d g (.atom i)=g.root (nv M 2) i M.zero M.zero := by cases d <;> rfl

theorem mleaf_exact (M : Model) (e : Env) (n : NEnv M) (s : SEnv M) (p : Formula)
    (h : NoSE p=true) :
    Eval M n s (leaf e p) ↔ mspec 0 (evalEnv M e n s)
      (expandM M (evalEnv M e n s).ν (evalEnv M e n s).W s p) := by
  cases p with
  | falsum|truth=>simp [leaf,expandM,mspec,Eval,mroot_exact,evalTerm]
  | eq a b|le a b=>simp only [leaf,fixed,expandM,mspec,Eval,mroot_exact,mterm_val,evalTerm]
  | strEq i j=>simp [NoSE] at h
  | bit a i=>
    rw [leaf,expandM]
    by_cases hi : i=1
    · subst i
      simp only [if_true,Eval,V0.lt,mroot_exact,mterm_val,mval_C,evalTerm]
      let g:=evalEnv M e n s
      let x:=mterm M g.ν g.W s a
      change ((strict M x g.W ∧ g.root (nv M 2) x M.zero M.zero)∨
        (¬strict M x g.W ∧ g.root M.zero M.zero M.zero M.zero)) ↔ _
      change _ ↔ mspec 0 g (if strict M x g.W then .atom x else .constant False)
      by_cases hx : strict M x g.W <;> simp [hx,mspec]
    · simp [hi,mspec,fixed,Eval,mroot_exact,mterm_val,evalTerm]
  | not p|and p q|or p q|implies p q|allLE t p|someLE t p => rfl


theorem mspec_updateν {M : Model} (d : Nat) (g : MP M) (ν : NEnv M) (p : Tree M) :
    mspec d {g with ν:=ν} p ↔ mspec d g p := by
  induction d generalizing g p with
  | zero=>cases p <;> rfl
  | succ d ih=>
    cases p with
    | atom i|constant b=>rfl
    | not p=>exact or_congr Iff.rfl (ih (g.child d M.zero) p)
    | all c ps|any c ps=>
      simp only [mspec,MP.root,MP.child]
      apply or_congr Iff.rfl
      exact exists_congr (fun i=>and_congr Iff.rfl (ih (g.child d i) (ps i)))

theorem mspec_boundChild {M : Model} (d : Nat) (g : MP M) (i : M.Num) (p : Tree M) :
    mspec d (g.boundChild d i) p ↔ mspec d (g.child d i) p :=
  mspec_updateν d (g.child d i) (push i g.ν) p

theorem two_exists {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
    (P : M.Num→Prop) :
    (∃ i,strict M i (nv M 2)∧P i) ↔ P M.zero∨P M.one := by
  simp only [two_indices F H s]
  constructor
  · rintro ⟨i,(rfl|rfl),h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨M.zero,Or.inl rfl,h⟩
    · exact ⟨M.one,Or.inr rfl,h⟩

/- Exact semantics of the original literal acquisition formula over
arbitrary, including nonstandard, V0 models. -/
set_option maxHeartbeats 4000000 in
theorem acquire_model_exact (M : Model) (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom)
    (d : Nat) (e : Env) (n : NEnv M) (s : SEnv M) (p : Formula) (h : NoSE p=true) :
    Eval M n s (acquire d e p) ↔ mspec d (evalEnv M e n s)
      (expandM M (evalEnv M e n s).ν (evalEnv M e n s).W s p) := by
  induction d generalizing e n p with
  | zero=>exact mleaf_exact M e n s p h
  | succ d ih=>
    cases p with
    | falsum|truth|eq _ _|le _ _=>
      have hh:=mleaf_exact M e n s _ h
      simpa only [acquire,expandM,mspec_const] using hh
    | strEq i j=>simp [NoSE] at h
    | bit a i=>
      have hh:=mleaf_exact M e n s _ h
      simp only [acquire]
      unfold expandM at hh ⊢
      dsimp only at hh ⊢
      by_cases hi : i=1
      · simp only [hi,if_true] at hh ⊢
        split <;> simp_all only [if_true,if_false,mspec_atom,mspec_const]
      · simp only [if_neg hi,mspec_const] at hh ⊢
        exact hh
    | not p=>
      simp only [NoSE] at h
      simp only [acquire,expandM,Eval,mroot_exact,mval_C,childT_val,evalTerm,mspec,ih _ _ _ h,env_child_val]
      rfl
    | and p q=>
      simp only [NoSE,Bool.and_eq_true] at h
      simp only [acquire,expandM,Tree.conj,Eval,mroot_exact,mval_C,mspan_val,evalTerm,S,A,mspec,
        ih _ _ _ h.1,ih _ _ _ h.2,env_child_val,two_exists F H s,if_pos rfl,if_neg (one_ne_zero F H s)]
      rfl
    | or p q=>
      simp only [NoSE,Bool.and_eq_true] at h
      simp only [acquire,expandM,Tree.disj,Eval,mroot_exact,mval_C,mspan_val,evalTerm,S,A,mspec,
        ih _ _ _ h.1,ih _ _ _ h.2,env_child_val,two_exists F H s,if_pos rfl,if_neg (one_ne_zero F H s)]
      rfl
    | implies p q=>
      simp only [NoSE,Bool.and_eq_true] at h
      have hn : NoSE (.not p)=true := h.1
      simp only [acquire,expandM,Tree.disj,Eval,mroot_exact,mval_C,mspan_val,evalTerm,S,A,mspec,
        ih _ _ _ hn,ih _ _ _ h.2,env_child_val,two_exists F H s,if_pos rfl,if_neg (one_ne_zero F H s)]
      rfl
    | allLE t p=>
      simp only [NoSE] at h
      simp only [acquire,expandM,Eval,mroot_exact,mval_C,mspan_val,evalTerm,S,A,mspec,mterm_val,
        ih _ _ _ h,env_bound_val,mspec_boundChild,←F.B11]
      rfl
    | someLE t p=>
      simp only [NoSE] at h
      simp only [acquire,expandM,Eval,mroot_exact,mval_C,mspan_val,evalTerm,S,A,mspec,mterm_val,
        ih _ _ _ h,env_bound_val,mspec_boundChild,←F.B11]
      rfl

theorem acquire_native_model_exact (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (e : Env) (n : NEnv M) (s : SEnv M) (k : PaperI.Native.Kind) :
    let p:=PaperI.RankFormula.validNativeTraceFormula k
    Eval M n s (acquire (formulaDepth p) e p) ↔
      mspec (formulaDepth p) (evalEnv M e n s)
        (expandM M (evalEnv M e n s).ν (evalEnv M e n s).W s p) :=
  acquire_model_exact M (basic_facts M H s) H _ e n s _ (native_NoSE k)


def MWell {M : Model} (W B : M.Num) : Nat→Tree M→Prop
  | _,.atom i=>strict M i W
  | _,.constant _=>True
  | 0,_=>False
  | d+1,.not p=>M.le M.one B∧MWell W B d p
  | d+1,.all c es|d+1,.any c es=>M.le c B∧∀ i,strict M i c→MWell W B d (es i)

section Interval
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem mul_oneI (a : M.Num) : M.mul a M.one=a := by
  rw [←nv_one F H s]
  change M.mul a (suc M M.zero)=a
  rw [F.B6,F.B5,zero_add F H s]

theorem one_le_of_posI (a : M.Num) (ha : strict M M.zero a) : M.le M.one a := by
  have h:=suc_le_of_strict F _ _ ha
  simpa [suc,zero_add F H s] using h

theorem pos_of_one_leI (a : M.Num) (ha : M.le M.one a) : strict M M.zero a :=
  strict_le_trans F H s _ _ _ (by rw [←nv_one F H s];exact nv_strict F 0 1 (by decide)) ha

theorem mul_posI (a b : M.Num) (ha : strict M M.zero a) (hb : strict M M.zero b) :
    strict M M.zero (M.mul a b) := by
  apply pos_of_one_leI F H s
  have h1:=mul_mono F H s M.one a b (one_le_of_posI F H s _ ha)
  have h2:=mul_mono_left F H s M.one b M.one (one_le_of_posI F H s _ hb)
  rw [mul_oneI F H s] at h2
  -- h2 gives b≥1 after commutation; h1 gives a*b≥1*b.
  rw [mul_comm F H s M.one b,mul_oneI F H s] at h1
  exact le_trans F H s _ _ _ (one_le_of_posI F H s _ hb) h1

theorem span_posI (B : M.Num) (d : Nat) : strict M M.zero (mspan M B d) := by
  unfold mspan
  induction d with
  | zero=>rw [mpow,←nv_one F H s];exact nv_strict F 0 1 (by decide)
  | succ d ih=>
    rw [mpow]
    apply mul_posI F H s _ _ ih
    exact (F.B11 M.zero B).mp (F.B9 B)

theorem span_stepI (B : M.Num) (d : Nat) :
    mspan M B (d+1)=M.add (M.mul B (mspan M B d)) (mspan M B d) := by
  unfold mspan
  rw [mpow,mul_comm F H s (mpow M (suc M B) d) (suc M B),suc_mul F H s]

theorem span_monoI (B : M.Num) (d : Nat) : M.le (mspan M B d) (mspan M B (d+1)) := by
  rw [span_stepI F H s,add_comm F H s]
  exact F.B8 _ _

theorem child_loI (B : M.Num) (d : Nat) (base i : M.Num) :
    strict M base (mchild M B d base i) := by
  exact strict_le_trans F H s _ _ _ ((F.B11 base base).mp (le_refl F _)) (F.B8 _ _)

theorem child_hiI (B : M.Num) (d : Nat) (base i : M.Num) (hi : strict M i B) :
    M.le (M.add (mchild M B d base i) (mspan M B d)) (M.add base (mspan M B (d+1))) := by
  let u:=mspan M B d
  have hm:=mul_mono F H s (suc M i) B u (suc_le_of_strict F _ _ hi)
  have hu:=one_le_of_posI F H s u (span_posI F H s B d)
  have h1:=add_le_add_left F H s _ _ (suc M base) hm
  have h2:=add_le_add_left F H s M.one u (M.mul B u) hu
  have h3:=add_le_add_left F H s _ _ base h2
  change M.le (M.add (M.add (suc M base) (M.mul i u)) u) (M.add base (mspan M B (d+1)))
  rw [add_assoc F H s,←suc_mul F H s,span_stepI F H s]
  apply le_trans F H s _ _ _ h1
  have he : M.add (suc M base) (M.mul B u)=M.add base (M.add M.one (M.mul B u)) := by
    unfold suc
    rw [add_assoc F H s]
  rw [he,add_comm F H s M.one (M.mul B u)]
  exact h3

def InsideI (M : Model) (B : M.Num) (d : Nat) (base i y : M.Num) : Prop :=
  M.le (mchild M B d base i) y ∧ strict M y (M.add (mchild M B d base i) (mspan M B d))

theorem inside_disjointI (B : M.Num) (d : Nat) (base i j y : M.Num)
    (hi : InsideI M B d base i y) (hj : InsideI M B d base j y) : i=j := by
  let u:=mspan M B d
  obtain ⟨a,ha⟩:=(le_difference F H s _ _).mp hi.1
  obtain ⟨b,hb⟩:=(le_difference F H s _ _).mp hj.1
  have hsa : strict M a u := by
    apply strict_cancel_add_left F H s (mchild M B d base i)
    simpa [ha] using hi.2
  have hsb : strict M b u := by
    apply strict_cancel_add_left F H s (mchild M B d base j)
    simpa [hb] using hj.2
  have he : M.add (mchild M B d base i) a=M.add (mchild M B d base j) b := ha.trans hb.symm
  unfold mchild at he
  rw [add_assoc F H s,add_assoc F H s] at he
  have hh:=add_cancel_left F H s _ _ _ he
  exact (rect_unique_general F H s i j a b u hsa hsb hh).1

theorem root_insideI (B base node : M.Num) (d : Nat) (he : node=base) :
    M.le base node ∧ strict M node (M.add base (mspan M B d)) := by
  rw [he]
  refine ⟨le_refl F _,?_⟩
  have hpos:=span_posI F H s B d
  have hstrict:=add_strict_left F H s M.zero (mspan M B d) base hpos
  rw [add_comm F H s base M.zero,zero_add F H s] at hstrict
  exact hstrict

/-- All active model-relative gate nodes occupy their legitimate reserved
interval, even for nonstandard fanout and nonstandard addresses. -/
theorem mspec_interval (d : Nat) (g : MP M) (e : Tree M) (hw : MWell g.W g.B d e)
    (h : mspec d g e) : M.le g.base g.node ∧ strict M g.node (M.add g.base (mspan M g.B d)) := by
  induction d generalizing g e with
  | zero=>
    cases e with
    | atom i=>exact root_insideI F H s _ _ _ _ h.1
    | constant p=>rcases h with ⟨_,h⟩|⟨_,h⟩ <;> exact root_insideI F H s _ _ _ _ h.1
    | not p|all c ps|any c ps=>exact False.elim hw
  | succ d ih=>
    cases e with
    | atom i=>exact root_insideI F H s _ _ _ _ h.1
    | constant p=>rcases h with ⟨_,h⟩|⟨_,h⟩ <;> exact root_insideI F H s _ _ _ _ h.1
    | not p=>
      rcases h with h|h
      · exact root_insideI F H s _ _ _ _ h.1
      · have hh:=ih (g.child d M.zero) p hw.2 h
        have hi : strict M M.zero g.B:=pos_of_one_leI F H s _ hw.1
        exact ⟨le_trans F H s _ _ _ (child_loI F H s g.B d g.base M.zero).1 hh.1,
          strict_le_trans F H s _ _ _ hh.2 (child_hiI F H s g.B d g.base M.zero hi)⟩
    | all c ps|any c ps=>
      rcases h with h|⟨i,hi,h⟩
      · exact root_insideI F H s _ _ _ _ h.1
      · have hh:=ih (g.child d i) (ps i) (hw.2 i hi) h
        have hi':strict M i g.B:=strict_le_trans F H s _ _ _ hi hw.1
        exact ⟨le_trans F H s _ _ _ (child_loI F H s g.B d g.base i).1 hh.1,
          strict_le_trans F H s _ _ _ hh.2 (child_hiI F H s g.B d g.base i hi')⟩


def mparam (M : Model) (W B base y k x c r : M.Num) : MP M :=
  ⟨fun _=>M.zero,W,B,base,y,k,x,c,r⟩
omit F H s in
theorem mparam_child (W B base y k x c r i : M.Num) (d : Nat) :
    (mparam M W B base y k x c r).child d i=mparam M W B (mchild M B d base i) y k x c r := rfl

omit F H s in
theorem mparam_root_unique {W B base y k x c r k' x' c' r' tag a n step : M.Num}
    (h : (mparam M W B base y k x c r).root tag a n step)
    (h' : (mparam M W B base y k' x' c' r').root tag a n step) : k=k'∧x=x'∧c=c'∧r=r' := by
  rcases h with ⟨_,hk,hx,hc,hr⟩
  rcases h' with ⟨_,hk',hx',hc',hr'⟩
  exact ⟨hk.trans hk'.symm,hx.trans hx'.symm,hc.trans hc'.symm,hr.trans hr'.symm⟩

theorem spec_child_insideI {W B base y k x c r i : M.Num} {d : Nat} {e : Tree M}
    (hw : MWell W B d e) (h : mspec d (mparam M W B (mchild M B d base i) y k x c r) e) :
    InsideI M B d base i y :=
  mspec_interval F H s d _ e hw h

theorem root_ne_childI {B base y i : M.Num} {d : Nat} (h : InsideI M B d base i y) : y≠base := by
  have hs:=strict_le_trans F H s _ _ _ (child_loI F H s B d base i) h.1
  exact fun he=>hs.2 he.symm

/-- All four acquired model gate fields are unique at a fixed node.
The proof uses only the actual V0 rectangle disjointness theorem, including
nonstandard stride and addresses, and the model-relative fanout cap. -/
theorem mspec_unique (W B base y k x c r k' x' c' r' : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e)
    (h : mspec d (mparam M W B base y k x c r) e) (h' : mspec d (mparam M W B base y k' x' c' r') e) :
    k=k'∧x=x'∧c=c'∧r=r' := by
  induction d generalizing base e with
  | zero=>
    cases e with
    | constant p=>
      rcases h with ⟨hp,h⟩|⟨hp,h⟩ <;> rcases h' with ⟨hp',h'⟩|⟨hp',h'⟩
      · exact mparam_root_unique h h'
      · contradiction
      · contradiction
      · exact mparam_root_unique h h'
    | atom i|not p|all n ps|any n ps=>exact mparam_root_unique h h'
  | succ d ih=>
    cases e with
    | atom i=>exact mparam_root_unique h h'
    | constant p=>
      rcases h with ⟨hp,h⟩|⟨hp,h⟩ <;> rcases h' with ⟨hp',h'⟩|⟨hp',h'⟩
      · exact mparam_root_unique h h'
      · contradiction
      · contradiction
      · exact mparam_root_unique h h'
    | not p=>
      simp only [mspec,mparam_child] at h h'
      rcases h with h|h <;> rcases h' with h'|h'
      · exact mparam_root_unique h h'
      · exact False.elim ((root_ne_childI F H s (spec_child_insideI F H s hw.2 h')) h.1)
      · exact False.elim ((root_ne_childI F H s (spec_child_insideI F H s hw.2 h)) h'.1)
      · exact ih _ _ hw.2 h h'
    | all n ps|any n ps=>
      simp only [mspec,mparam_child] at h h'
      rcases h with h|⟨i,hi,h⟩ <;> rcases h' with h'|⟨j,hj,h'⟩
      · exact mparam_root_unique h h'
      · exact False.elim ((root_ne_childI F H s (spec_child_insideI F H s (hw.2 j hj) h')) h.1)
      · exact False.elim ((root_ne_childI F H s (spec_child_insideI F H s (hw.2 i hi) h)) h'.1)
      · have hI:=spec_child_insideI F H s (hw.2 i hi) h
        have hJ:=spec_child_insideI F H s (hw.2 j hj) h'
        have he:=inside_disjointI F H s B d base i j y hI hJ
        subst j
        exact ih _ _ (hw.2 i hi) h h'


/-- Canonical padding arithmetic is genuinely internal in bare V0. -/
theorem pad_equationI (a b : M.Num) :
    M.add (M.mul (nv M 3) a) (M.mul (nv M 4) b)=
      M.add (M.mul (nv M 3) (M.add a b)) b := by
  rw [show nv M 4=suc M (nv M 3) from rfl,suc_mul F H s,mul_add F H s,add_assoc F H s]


theorem pad_uniqueI (a b a' b' : M.Num)
    (hb : strict M b (nv M 3)) (hb' : strict M b' (nv M 3))
    (he : M.add (M.mul (nv M 3) a) (M.mul (nv M 4) b)=M.add (M.mul (nv M 3) a') (M.mul (nv M 4) b')) :
    a=a'∧b=b' := by
  rw [pad_equationI F H s,pad_equationI F H s,mul_comm F H s (nv M 3) (M.add a b),
    mul_comm F H s (nv M 3) (M.add a' b')] at he
  obtain ⟨h1,h2⟩:=rect_unique_general F H s _ _ _ _ _ hb hb' he
  subst b'
  exact ⟨add_cancel_right F H s _ _ _ h1,rfl⟩

theorem pad_totalI (z : M.Num) (hz : M.le (nv M 6) z) :
    ∃ a b,M.le a z∧strict M b (nv M 3)∧
      M.add (M.mul (nv M 3) a) (M.mul (nv M 4) b)=z := by
  obtain ⟨q,hq,b,hb,hqr⟩:=ATGPaperIIICNBare.divmod_total F H s z (nv M 3) (nv_strict F 0 3 (by decide))
  have hq2 : M.le (nv M 2) q := by
    by_cases hq2 : M.le (nv M 2) q
    · exact hq2
    · have hs : strict M q (nv M 2) := by
        rcases F.B10 q (nv M 2) with h|h
        · exact ⟨h,fun he=>hq2 (he ▸ le_refl F _)⟩
        · contradiction
      obtain ⟨i,hi,he⟩:=numeral_strict_exhaust F q 2 hs
      obtain ⟨j,hj,hbe⟩:=numeral_strict_exhaust F b 3 hqr.2
      unfold ATGPaperIIICNBare.QRM at hqr
      rw [he,hbe,nv_mul F,nv_add F] at hqr
      have hbad:=nv_strict F (3*i+j) 6 (by omega)
      exact False.elim ((strict_le_trans F H s _ _ _ hbad (hqr.1 ▸ hz)).2 rfl)
  have hb2 : M.le b (nv M 2) := by
    obtain ⟨i,hi,he⟩:=numeral_strict_exhaust F b 3 hqr.2
    rw [he]
    exact nv_le F _ _ (by omega)
  obtain ⟨a,ha⟩:=(le_difference F H s b q).mp (le_trans F H s _ _ _ hb2 hq2)
  have ha' : M.le a z := by
    apply le_trans F H s a q z _ hq
    rw [←ha,add_comm F H s]
    exact F.B8 _ _
  refine ⟨a,b,ha',hqr.2,?_⟩
  rw [pad_equationI F H s,add_comm F H s a b,ha]
  exact hqr.1.symm

/-- Doubled prefix equation has at most one length in V0; no counting
axiom or standard arithmetic transfer is used. -/
theorem prefix_uniqueI (u u' step c rhs : M.Num)
    (h : M.add (M.mul (nv M 2) u) (M.mul step c)=rhs)
    (h' : M.add (M.mul (nv M 2) u') (M.mul step c)=rhs) : u=u' := by
  have hmul:=add_cancel_right F H s _ _ _ (h.trans h'.symm)
  rw [mul_comm F H s (nv M 2) u,mul_comm F H s (nv M 2) u'] at hmul
  have he : M.add (M.mul u (nv M 2)) M.zero=M.add (M.mul u' (nv M 2)) M.zero := by rw [hmul]
  exact (rect_unique_general F H s u u' M.zero M.zero (nv M 2)
    (nv_strict F 0 2 (by decide)) (nv_strict F 0 2 (by decide)) he).1


theorem doubleI (a : M.Num) : M.mul (nv M 2) a=M.add a a := by
  rw [show nv M 2=suc M (nv M 1) from rfl,suc_mul F H s,nv_one F H s,mul_comm F H s M.one a,mul_oneI F H s]

theorem square_sucI (a : M.Num) :
    M.mul (suc M a) (suc M a)=M.add (M.add (M.add (M.mul a a) a) a) M.one := by
  rw [suc_mul F H s,F.B6]
  unfold suc
  rw [←add_assoc F H s]

/-- V0 proves existence of the triangular half using bounded induction
with quadratic bound. This is not a standard finite sum or counting axiom. -/
theorem triangular_totalI (c : M.Num) :
    ∃ t,M.le t (M.mul c c) ∧ M.add (M.mul (nv M 2) t) c=M.mul c c := by
  let p : Formula := .someLE (.mul (.var 0) (.var 0))
    (.eq (.add (.mul (C 2) (.var 0)) (.var 1)) (.mul (.var 1) (.var 1)))
  let n : NEnv M := fun _=>M.zero
  have he (c : M.Num) : Eval M (push c n) s p ↔
    ∃ t,M.le t (M.mul c c) ∧ M.add (M.mul (nv M 2) t) c=M.mul c c := by
    simp [p,Eval,evalTerm,push,mval_C]
  apply (he c).mp
  apply induction_at F H p n s
  · apply (he M.zero).mpr
    refine ⟨M.zero,?_,?_⟩
    · rw [F.B5];exact le_refl F _
    · rw [F.B5,F.B3,F.B5]
  · intro a h
    obtain ⟨t,ht,heq⟩:=(he a).mp h
    apply (he (suc M a)).mpr
    refine ⟨M.add t a,?_,?_⟩
    · rw [square_sucI F H s]
      have h1:=add_le_add_right F H s _ _ a ht
      have h2:=F.B8 (M.add (M.mul a a) a) a
      have h3:=F.B8 (M.add (M.add (M.mul a a) a) a) M.one
      exact le_trans F H s _ _ _ h1 (le_trans F H s _ _ _ h2 h3)
    · rw [square_sucI F H s,mul_add F H s,doubleI F H s a]
      have hh : M.add (M.add (M.mul (nv M 2) t) (M.add a a)) (suc M a)=
          M.add (M.add (M.add (M.add (M.mul (nv M 2) t) a) a) a) M.one := by
        unfold suc
        letI : Std.Associative M.add := ⟨add_assoc F H s⟩
        letI : Std.Commutative M.add := ⟨add_comm F H s⟩
        ac_rfl
      rw [hh,heq]

/-- The exact equation used in recordFieldRel is solvable in every V0 model
with an explicit polynomial numerical upper bound. -/
theorem prefix_totalI (start step count : M.Num) :
    ∃ u,M.le u (M.add (M.mul count (M.add start (nv M 3))) (M.mul step (M.mul count count))) ∧
      M.add (M.mul (nv M 2) u) (M.mul step count)=
        M.add (M.mul (nv M 2) (M.mul count (M.add start (nv M 3)))) (M.mul step (M.mul count count)) := by
  obtain ⟨t,ht,ht'⟩:=triangular_totalI F H s count
  let x:=M.mul count (M.add start (nv M 3))
  refine ⟨M.add x (M.mul step t),add_le_add_left F H s _ _ x (mul_mono_left F H s _ _ _ ht),?_⟩
  rw [mul_add F H s,add_assoc F H s]
  change M.add (M.mul (nv M 2) x) (M.add (M.mul (nv M 2) (M.mul step t)) (M.mul step count))=
    M.add (M.mul (nv M 2) x) (M.mul step (M.mul count count))
  have hm : M.mul (nv M 2) (M.mul step t)=M.mul step (M.mul (nv M 2) t) := by
    rw [←mul_assoc F H s,mul_comm F H s (nv M 2) step,mul_assoc F H s]
  rw [hm,←mul_add F H s,ht']


def prefixBoundI (M : Model) (start step count : M.Num) :=
  M.add (M.mul count (M.add start (nv M 3))) (M.mul step (M.mul count count))

def prefixEqI (M : Model) (start step count u : M.Num) : Prop :=
  M.add (M.mul (nv M 2) u) (M.mul step count)=
    M.add (M.mul (nv M 2) (M.mul count (M.add start (nv M 3)))) (M.mul step (M.mul count count))

def recordBodyI (M : Model) (hn u : M.Num) := M.add (M.add (nv M 5) hn) u
def recordEqI (M : Model) (L hn u a b : M.Num) : Prop :=
  L=M.add (M.add (recordBodyI M hn u) (M.mul (nv M 3) a)) (M.mul (nv M 4) b)

def RecordArithmeticI (M : Model) (L hn x step count u a b : M.Num) : Prop :=
  M.le u L ∧ prefixEqI M x step count u ∧ M.le a L ∧ M.le b (nv M 2) ∧ recordEqI M L hn u a b

theorem recordArithmetic_total (L hn x step count : M.Num)
    (hL : M.le (M.add (recordBodyI M hn (prefixBoundI M x step count)) (nv M 6)) L) :
    ∃ u a b,RecordArithmeticI M L hn x step count u a b := by
  obtain ⟨u,hu,he⟩:=prefix_totalI F H s x step count
  have hm : M.le (recordBodyI M hn u) (recordBodyI M hn (prefixBoundI M x step count)) :=
    add_le_add_left F H s _ _ _ hu
  have hc : M.le (M.add (recordBodyI M hn u) (nv M 6)) L :=
    le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ hm) hL
  have hbody : M.le (recordBodyI M hn u) L := le_trans F H s _ _ _ (F.B8 _ _) hc
  have huL : M.le u L := by
    apply le_trans F H s _ _ _ _ hbody
    unfold recordBodyI
    rw [add_comm F H s (M.add (nv M 5) hn) u]
    exact F.B8 _ _
  obtain ⟨z,hz⟩:=(le_difference F H s _ _).mp hbody
  have hz6 : M.le (nv M 6) z := by
    apply le_cancel_add_left F H s (recordBodyI M hn u)
    rwa [hz]
  obtain ⟨a,b,ha,hb,hab⟩:=pad_totalI F H s z hz6
  have hb2 : M.le b (nv M 2) := by
    obtain ⟨i,hi,he⟩:=numeral_strict_exhaust F b 3 hb
    rw [he];exact nv_le F _ _ (by omega)
  have hzL : M.le z L := by rw [←hz,add_comm F H s];exact F.B8 _ _
  refine ⟨u,a,b,huL,he,le_trans F H s _ _ _ ha hzL,hb2,?_⟩
  unfold recordEqI
  rw [add_assoc F H s,hab,hz]

theorem recordArithmetic_unique (L hn x step count u a b u' a' b' : M.Num)
    (h : RecordArithmeticI M L hn x step count u a b)
    (h' : RecordArithmeticI M L hn x step count u' a' b') :
    u=u'∧a=a'∧b=b' := by
  have he:=prefix_uniqueI F H s u u' step count _ h.2.1 h'.2.1
  subst u'
  have heq : M.add (M.add (recordBodyI M hn u) (M.mul (nv M 3) a)) (M.mul (nv M 4) b)=
    M.add (M.add (recordBodyI M hn u) (M.mul (nv M 3) a')) (M.mul (nv M 4) b') :=
      h.2.2.2.2.symm.trans h'.2.2.2.2
  rw [add_assoc F H s,add_assoc F H s] at heq
  have hpa : strict M b (nv M 3):=(F.B11 b (nv M 2)).mp h.2.2.2.1
  have hpb : strict M b' (nv M 3):=(F.B11 b' (nv M 2)).mp h'.2.2.2.1
  exact ⟨rfl,pad_uniqueI F H s a b a' b' hpa hpb (add_cancel_left F H s _ _ _ heq)⟩

end Interval

def fieldsI (M : Model) (f v hn hp x step count pol a b : M.Num) : Prop :=
  (f=M.zero∧v=hn)∨(f=M.one∧v=hp)∨(f=nv M 2∧v=x)∨(f=nv M 3∧v=step)∨
  (f=nv M 4∧v=count)∨(f=nv M 5∧v=pol)∨(f=nv M 6∧v=a)∨(f=nv M 7∧v=b)

def MFieldRaw (M : Model) (L f v hn hp x step count pol : M.Num) : Prop :=
  ∃ u a b,RecordArithmeticI M L hn x step count u a b∧fieldsI M f v hn hp x step count pol a b

theorem mval_plus (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (a b : E) :
    V M n s d (plus a b)=M.add (V M n s d a) (V M n s d b) := rfl
theorem mval_times (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (a b : E) :
    V M n s d (times a b)=M.mul (V M n s d a) (V M n s d b) := rfl
theorem mval_N (M : Model) (n : NEnv M) (s : SEnv M) (d i : Nat) :
    V M n s d (N i)=nv M i := mval_C M n s i
theorem mval_zero (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) :
    V M n s d zero=M.zero := rfl
theorem mval_one (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) :
    V M n s d one=M.one := rfl

set_option maxHeartbeats 4000000 in
theorem mrecordField_sem (M : Model) (F : BasicFacts M) (n : NEnv M) (s : SEnv M) (d : Nat)
    (L f v hn hp x step count pol : E)
    (hL : Stable L d) (hf : Stable f d) (hv : Stable v d) (hhn : Stable hn d) (hhp : Stable hp d)
    (hx : Stable x d) (hst : Stable step d) (hc : Stable count d) (hpol : Stable pol d) :
    Eval M n s (recordFieldRel L f v hn hp x step count pol d) ↔
      MFieldRaw M (V M n s d L) (V M n s d f) (V M n s d v)
        (V M n s d hn) (V M n s d hp) (V M n s d x) (V M n s d step) (V M n s d count) (V M n s d pol) := by
  simp only [recordFieldRel,prefixRel,fixedOr,eval_ex,eval_conj,eval_disj,eval_eqE,eval_false,
    mval_plus,mval_times,mval_N,mval_zero,mval_one,val_boundVar,
    shift_stable hL,shift_stable hx,shift_stable hst,shift_stable hc,
    stable_vals_3 hL,stable_vals_3 hf,stable_vals_3 hv,stable_vals_3 hhn,stable_vals_3 hhp,
    stable_vals_3 hx,stable_vals_3 hst,stable_vals_3 hc,stable_vals_3 hpol,
    stable_vals_2 (stable_boundVar d),shift_stable (stable_boundVar (d+1)),val_boundVar,F.B3,or_false]
  constructor
  · rintro ⟨u,hu,hp,a,ha,b,hb,he,hfield⟩
    exact ⟨u,a,b,⟨hu,hp,ha,hb,he⟩,hfield⟩
  · rintro ⟨u,a,b,⟨hu,hp,ha,hb,he⟩,hfield⟩
    exact ⟨u,hu,hp,a,ha,b,hb,he,hfield⟩


def fieldPick {M : Model} (i : Nat) (hn hp x step count pol a b : M.Num) : M.Num :=
  match i with | 0=>hn | 1=>hp | 2=>x | 3=>step | 4=>count | 5=>pol | 6=>a | _=>b

theorem nv_eq_iffI {M : Model} (F : BasicFacts M) (i j : Nat) : nv M i=nv M j ↔ i=j := by
  constructor
  · intro h;by_cases he : i=j
    · exact he
    · exact False.elim (nv_ne F i j he h)
  · rintro rfl;rfl

theorem fields_pickI {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
    (i : Nat) (hi : i<8) (v hn hp x step count pol a b : M.Num) :
    fieldsI M (nv M i) v hn hp x step count pol a b ↔ v=fieldPick i hn hp x step count pol a b := by
  have hc : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
  change _ ↔ _
  rcases hc with h|h|h|h|h|h|h|h <;> subst i
  all_goals simp [fieldsI,fieldPick,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]

/-- Every one of the eight acquired descriptor fields exists and is unique
in V0, with the explicit record capacity. No weak-theory prefix counting
or finite-model selection is needed. -/
theorem mfield_total_unique {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
    (L f hn hp x step count pol : M.Num)
    (hf : strict M f (nv M 8))
    (hL : M.le (M.add (recordBodyI M hn (prefixBoundI M x step count)) (nv M 6)) L) :
    ∃ v,MFieldRaw M L f v hn hp x step count pol∧
      ∀ v',MFieldRaw M L f v' hn hp x step count pol→v'=v := by
  obtain ⟨i,hi,rfl⟩:=numeral_strict_exhaust F f 8 hf
  obtain ⟨u,a,b,ha⟩:=recordArithmetic_total F H s L hn x step count hL
  let v:=fieldPick i hn hp x step count pol a b
  refine ⟨v,⟨u,a,b,ha,(fields_pickI F H s i hi _ _ _ _ _ _ _ _ _).mpr rfl⟩,?_⟩
  rintro v' ⟨u',a',b',ha',hf'⟩
  obtain ⟨hu,hA,hB⟩:=recordArithmetic_unique F H s L hn x step count u a b u' a' b' ha ha'
  subst a';subst b'
  exact (fields_pickI F H s i hi _ _ _ _ _ _ _ _ _).mp hf'

/-- Local semantic gate clauses (one root value per acquired descriptor):
constants, input-copy, NOT, and model-unbounded AND/OR. This is the same
truth condition encoded by the signed root and child-progression records. -/
def GateSatI (M : Model) (a : M.Num→Prop) (y k x c r : M.Num) : Prop :=
  (k=M.zero→¬a y) ∧ (k=M.one→a y) ∧ (k=nv M 2→(a y↔a x)) ∧
  (k=nv M 3→(a y↔¬a x)) ∧
  (k=nv M 4→(a y↔∀ i,strict M i c→a (M.add x (M.mul i r)))) ∧
  (k=nv M 5→(a y↔∃ i,strict M i c∧a (M.add x (M.mul i r))))

def MGateCheck (M : Model) (W B base : M.Num) (d : Nat) (e : Tree M) (a : M.Num→Prop) : Prop :=
  ∀ y k x c r,mspec d (mparam M W B base y k x c r) e→GateSatI M a y k x c r

/-- Local acquired gate equations force the correct root value in the
actual model, regardless of nonstandard fanout. -/
theorem mgateCheck_sound {M : Model} (W B base : M.Num) (d : Nat) (e : Tree M) (a : M.Num→Prop)
    (hw : MWell W B d e) (hs : MGateCheck M W B base d e a) :
    a base↔e.eval a := by
  induction d generalizing base e with
  | zero=>
    cases e with
    | atom i=>exact (hs base (nv M 2) i M.zero M.zero ⟨rfl,rfl,rfl,rfl,rfl⟩).2.2.1 rfl
    | constant p=>
      by_cases hp : p
      · have h:=(hs base M.one M.zero M.zero M.zero (Or.inl ⟨hp,⟨rfl,rfl,rfl,rfl,rfl⟩⟩)).2.1 rfl
        exact ⟨fun _=>hp,fun _=>h⟩
      · have h:=(hs base M.zero M.zero M.zero M.zero (Or.inr ⟨hp,⟨rfl,rfl,rfl,rfl,rfl⟩⟩)).1 rfl
        exact ⟨fun ha=>False.elim (h ha),fun hp'=>False.elim (hp hp')⟩
    | not p|all c es|any c es=>exact False.elim hw
  | succ d ih=>
    cases e with
    | atom i=>exact (hs base (nv M 2) i M.zero M.zero ⟨rfl,rfl,rfl,rfl,rfl⟩).2.2.1 rfl
    | constant p=>
      by_cases hp : p
      · have h:=(hs base M.one M.zero M.zero M.zero (Or.inl ⟨hp,⟨rfl,rfl,rfl,rfl,rfl⟩⟩)).2.1 rfl
        exact ⟨fun _=>hp,fun _=>h⟩
      · have h:=(hs base M.zero M.zero M.zero M.zero (Or.inr ⟨hp,⟨rfl,rfl,rfl,rfl,rfl⟩⟩)).1 rfl
        exact ⟨fun ha=>False.elim (h ha),fun hp'=>False.elim (hp hp')⟩
    | not p=>
      have hr:=(hs base (nv M 3) (mchild M B d base M.zero) M.zero M.zero (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)).2.2.2.1 rfl
      have hc : MGateCheck M W B (mchild M B d base M.zero) d p a := by
        intro y k x c r h;exact hs y k x c r (Or.inr h)
      exact hr.trans (not_congr (ih _ _ hw.2 hc))
    | all c es =>
      have hr:=(hs base (nv M 4) (suc M base) c (mspan M B d) (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)).2.2.2.2.1 rfl
      rw [hr,Tree.eval]
      apply forall_congr'
      intro i
      constructor
      · intro h hi
        have hc : MGateCheck M W B (mchild M B d base i) d (es i) a := by
          intro y k x c r h;exact hs y k x c r (Or.inr ⟨i,hi,h⟩)
        exact (ih _ _ (hw.2 i hi) hc).mp (h hi)
      · intro h hi
        have hc : MGateCheck M W B (mchild M B d base i) d (es i) a := by
          intro y k x c r h;exact hs y k x c r (Or.inr ⟨i,hi,h⟩)
        exact (ih _ _ (hw.2 i hi) hc).mpr (h hi)
    | any c es =>
      have hr:=(hs base (nv M 5) (suc M base) c (mspan M B d) (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)).2.2.2.2.2 rfl
      rw [hr,Tree.eval]
      apply exists_congr
      intro i
      constructor
      · rintro ⟨hi,h⟩
        have hc : MGateCheck M W B (mchild M B d base i) d (es i) a := by
          intro y k x c r h;exact hs y k x c r (Or.inr ⟨i,hi,h⟩)
        exact ⟨hi,(ih _ _ (hw.2 i hi) hc).mp h⟩
      · rintro ⟨hi,h⟩
        have hc : MGateCheck M W B (mchild M B d base i) d (es i) a := by
          intro y k x c r h;exact hs y k x c r (Or.inr ⟨i,hi,h⟩)
        exact ⟨hi,(ih _ _ (hw.2 i hi) hc).mpr h⟩


theorem tree_eval_localI {M : Model} (W B : M.Num) (d : Nat) (e : Tree M) (hw : MWell W B d e)
    (a b : M.Num→Prop) (ha : ∀ i,strict M i W→(a i↔b i)) :
    e.eval a↔e.eval b := by
  induction d generalizing e with
  | zero=>
    cases e with
    | atom i=>exact ha i hw
    | constant p=>rfl
    | not p|all c es|any c es=>exact False.elim hw
  | succ d ih=>
    cases e with
    | atom i=>exact ha i hw
    | constant p=>rfl
    | not p=>exact not_congr (ih p hw.2)
    | all c es=>
      simp only [Tree.eval]
      constructor
      · intro h i hi;exact (ih (es i) (hw.2 i hi)).mp (h i hi)
      · intro h i hi;exact (ih (es i) (hw.2 i hi)).mpr (h i hi)
    | any c es=>
      simp only [Tree.eval]
      constructor
      · rintro ⟨i,hi,h⟩;exact ⟨i,hi,(ih (es i) (hw.2 i hi)).mp h⟩
      · rintro ⟨i,hi,h⟩;exact ⟨i,hi,(ih (es i) (hw.2 i hi)).mpr h⟩

/-- Model-relative backward implication of the gate equations:
with represented input trace bits, root truth is exactly truth of the
original formula. The pending raw parser bridge must establish MGateCheck
from its actual emitted signed clauses, rather than assume it. -/
theorem gate_root_native_formula {M : Model} (H : FullFormula.Satisfies M V0.Axiom)
    (k : PaperI.Native.Kind) (ν : NEnv M) (s : SEnv M) (W : M.Str) (B : M.Num) (a : M.Num→Prop)
    (ha : ∀ i,strict M i (M.length W)→(a i↔M.bit i W))
    (hw : MWell (M.length W) B (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
      (expandM M ν (M.length W) s (PaperI.RankFormula.validNativeTraceFormula k)))
    (hs : MGateCheck M (M.length W) B (M.length W) (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
      (expandM M ν (M.length W) s (PaperI.RankFormula.validNativeTraceFormula k)) a) :
    a (M.length W)↔Eval M ν (replaceTrace M s W) (PaperI.RankFormula.validNativeTraceFormula k) := by
  exact (mgateCheck_sound _ _ _ _ _ _ hw hs).trans
    ((tree_eval_localI _ _ _ _ hw a _ ha).trans
      (expandM_trace (basic_facts M H s) H s ν W _ (native_NoSE k)))

/-- Direct bounded-comprehension projection of an assignment's trace
input range. The marker is at its final physical bit, forced true by
the root formula. This returns a represented string, not a set of bits. -/
theorem trace_projection_v0 (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (A : M.Str) (W : M.Num) (_hm : strict M M.zero W)
    (marker : M.Num) (hmark : suc M marker=W) :
    ∃ t : M.Str,M.length t=W ∧ ∀ j,strict M j W→
      (M.bit j t↔j=marker∨M.bit j A) := by
  let p : Formula:=.or (.eq (.var 0) (.var 1)) (.bit (.var 0) 0)
  let n : NEnv M:=fun i=>if i=0 then marker else W
  let s : SEnv M:=fun _=>A
  let F:=basic_facts M H s
  obtain ⟨t,hl,hbits⟩ := (V0.comp_semantics M p (.var 1) n s).mp (H _ (V0.Axiom.compOf (.var 1) p) n s)
  change M.le (M.length t) W at hl
  have hbits' : ∀ j,strict M j W→(M.bit j t↔j=marker∨M.bit j A) := by
    intro j hj
    exact hbits j hj
  have hstrict : strict M marker W := by rw [←hmark];exact (F.B11 marker marker).mp (le_refl F _)
  have hb := (hbits' marker hstrict).mpr (Or.inl rfl)
  have hlen:=suc_le_of_strict F _ _ (F.L1 _ _ hb)
  rw [hmark] at hlen
  exact ⟨t,F.B7 _ _ hl hlen,hbits'⟩


/-- Exact original gate query syntax under the model's numeric/string
environment. The tree uses the actual nonstandard numbers. -/
theorem mGateRel_sem (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (d z : Nat) (p : Formula) (hp : NoSE p=true) (ν : Nat→E)
    (W B base node tag x count stride : E) (n : NEnv M) (s : SEnv M) :
    Eval M n s (gateRel d p ν W B base node tag x count stride z) ↔
      mspec d (mparam M (V M n s z W) (V M n s z B) (V M n s z base) (V M n s z node)
        (V M n s z tag) (V M n s z x) (V M n s z count) (V M n s z stride))
        (expandM M (fun i=>V M n s z (ν i)) (V M n s z W) s p) := by
  rw [gateRel,acquire_model_exact M (basic_facts M H s) H _ _ _ _ _ hp]
  exact (mspec_updateν d _ (fun _=>M.zero) _).symm

/-- The *actual* descriptor field formula has unique values (not merely
the abstract record equations). Here numeric variable zero is the output
field value, and the remaining numeric parameters are stable expressions
at the enclosing bind depth. -/
theorem mrecord_formula_total_unique (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (d : Nat) (L f hn hp x step count pol : E) (n : NEnv M) (s : SEnv M)
    (hL : Stable L d) (hf : Stable f d) (hhn : Stable hn d) (hhp : Stable hp d)
    (hx : Stable x d) (hst : Stable step d) (hc : Stable count d) (hpol : Stable pol d)
    (hfield : strict M (V M n s d f) (nv M 8))
    (hcap : M.le (M.add (recordBodyI M (V M n s d hn)
          (prefixBoundI M (V M n s d x) (V M n s d step) (V M n s d count))) (nv M 6)) (V M n s d L)) :
    ∃ v,Eval M (push v n) s (recordFieldRel L f (boundVar d) hn hp x step count pol (d+1)) ∧
      ∀ v',Eval M (push v' n) s (recordFieldRel L f (boundVar d) hn hp x step count pol (d+1))→v'=v := by
  let F:=basic_facts M H s
  have hsem (v : M.Num) :
    Eval M (push v n) s (recordFieldRel L f (boundVar d) hn hp x step count pol (d+1)) ↔
    MFieldRaw M (V M n s d L) (V M n s d f) v (V M n s d hn) (V M n s d hp)
      (V M n s d x) (V M n s d step) (V M n s d count) (V M n s d pol) := by
    rw [mrecordField_sem M F _ _ _ _ _ _ _ _ _ _ _ _
      (stable_weaken hL (by omega)) (stable_weaken hf (by omega)) (stable_boundVar d)
      (stable_weaken hhn (by omega)) (stable_weaken hhp (by omega)) (stable_weaken hx (by omega))
      (stable_weaken hst (by omega)) (stable_weaken hc (by omega)) (stable_weaken hpol (by omega))]
    simp only [shift_stable hL,shift_stable hf,shift_stable hhn,shift_stable hhp,shift_stable hx,
      shift_stable hst,shift_stable hc,shift_stable hpol,val_boundVar]
  obtain ⟨v,hv,huniq⟩:=mfield_total_unique F H s _ _ _ _ _ _ _ _ hfield hcap
  exact ⟨v,(hsem v).mpr hv,fun v' hv'=>huniq v' ((hsem v').mp hv')⟩

#print axioms mval_C
#print axioms mpow_val
#print axioms mspan_val
#print axioms childT_val
#print axioms env_child_val
#print axioms env_lift_val
#print axioms env_bound_val
#print axioms mroot_exact
#print axioms mterm_val
#print axioms mterm_trace
#print axioms nv_one
#print axioms two_indices
#print axioms one_ne_zero
#print axioms tree_conj_eval
#print axioms tree_disj_eval
#print axioms expandM_trace
#print axioms mspec_const
#print axioms mspec_atom
#print axioms mleaf_exact
#print axioms mspec_updateν
#print axioms mspec_boundChild
#print axioms two_exists
#print axioms acquire_model_exact
#print axioms acquire_native_model_exact
#print axioms mul_oneI
#print axioms one_le_of_posI
#print axioms pos_of_one_leI
#print axioms mul_posI
#print axioms span_posI
#print axioms span_stepI
#print axioms span_monoI
#print axioms child_loI
#print axioms child_hiI
#print axioms inside_disjointI
#print axioms root_insideI
#print axioms mspec_interval
#print axioms mparam_child
#print axioms mparam_root_unique
#print axioms spec_child_insideI
#print axioms root_ne_childI
#print axioms mspec_unique
#print axioms pad_equationI
#print axioms pad_uniqueI
#print axioms pad_totalI
#print axioms prefix_uniqueI
#print axioms doubleI
#print axioms square_sucI
#print axioms triangular_totalI
#print axioms prefix_totalI
#print axioms recordArithmetic_total
#print axioms recordArithmetic_unique
#print axioms mval_plus
#print axioms mval_times
#print axioms mval_N
#print axioms mval_zero
#print axioms mval_one
#print axioms mrecordField_sem
#print axioms nv_eq_iffI
#print axioms fields_pickI
#print axioms mfield_total_unique
#print axioms mgateCheck_sound
#print axioms tree_eval_localI
#print axioms gate_root_native_formula
#print axioms trace_projection_v0
#print axioms mGateRel_sem
#print axioms mrecord_formula_total_unique

end PaperI.PrefixInternal
