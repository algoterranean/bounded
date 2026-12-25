import GrammarVPVTheory

/-! Literal typed term/formula substitution and generic structure
semantics. The standard and quotient-cut interpretations are the
concrete models from Cycle1038. -/
namespace ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVSorted ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVTheory
open ATG.GrammarVPVSchemes
noncomputable section

abbrev PushCtx {k : Nat} (s : Ty) (ctx : Fin k→Ty) : Fin (k+1)→Ty := Fin.cases s ctx
abbrev Subs {k n : Nat} (ctx : Fin k→Ty) (dst : Fin n→Ty) :=
  (j : Fin k)→Term dst (ctx j)

def weakSub {k : Nat} {ctx : Fin k→Ty} (s : Ty) : Subs ctx (PushCtx s ctx) :=
  fun j=>.var j.succ

def liftSub {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (s : Ty) (sub : Subs ctx dst) : Subs (PushCtx s ctx) (PushCtx s dst) :=
  fun j=>Fin.cases (motive:=fun j=>Term (PushCtx s dst) (PushCtx s ctx j))
    (.var 0) (fun i=>tsubst (weakSub s) (sub i)) j

def instSub {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t : Term ctx s) :
    Subs (PushCtx s ctx) ctx :=
  fun j=>Fin.cases (motive:=fun j=>Term ctx (PushCtx s ctx j)) t Term.var j

def fsubst {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : Subs ctx dst) : Formula ctx→Formula dst
  | .mat p=>.mat (msubst sub p)
  | .impl a b=>.impl (fsubst sub a) (fsubst sub b)
  | .all s a=>.all s (fsubst (liftSub s sub) a)

def weaken {k : Nat} {ctx : Fin k→Ty} (s : Ty) (p : Formula ctx) : Formula (PushCtx s ctx) :=
  fsubst (weakSub s) p

def instantiate {k : Nat} {ctx : Fin k→Ty} {s : Ty} (p : Formula (PushCtx s ctx))
    (t : Term ctx s) : Formula ctx :=
  fsubst (instSub t) p

structure Interp where
  carrier : Ty→Type
  applyOp : {k : Nat}→{arg : Fin k→Ty}→{s : Ty}→Op k arg s→
    ((j : Fin k)→carrier (arg j))→carrier s

abbrev IEnv (M : Interp) {k : Nat} (ctx : Fin k→Ty) :=
  (j : Fin k)→M.carrier (ctx j)

def push (M : Interp) {k : Nat} {ctx : Fin k→Ty} (s : Ty)
    (v : M.carrier s) (x : IEnv M ctx) : IEnv M (PushCtx s ctx) :=
  fun j=>Fin.cases (motive:=fun j=>M.carrier (PushCtx s ctx j)) v x j

def ev (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) :
    {s : Ty}→Term ctx s→M.carrier s
  | _,.var j=>x j
  | _,.app f ts=>M.applyOp f (fun j=>ev M x (ts j))

def satM (M : Interp) {k : Nat} {ctx : Fin k→Ty} (x : IEnv M ctx) : Matrix ctx→Prop
  | .falsum=>False
  | .equal a b=>ev M x a=ev M x b
  | .impl a b=>satM M x a→satM M x b

def sat (M : Interp) : {k : Nat}→{ctx : Fin k→Ty}→IEnv M ctx→Formula ctx→Prop
  | _,_,x,.mat p=>satM M x p
  | _,_,x,.impl a b=>sat M x a→sat M x b
  | _,_,x,.all s p=>∀ v : M.carrier s,sat M (push M s v x) p

theorem ev_tsubst (M : Interp) {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : Subs ctx dst) (x : IEnv M dst) {s : Ty} (t : Term ctx s) :
    ev M x (tsubst sub t)=ev M (fun j=>ev M x (sub j)) t := by
  induction t with
  | var=>rfl
  | app f args ih =>
    simp only [tsubst,ev]
    exact congrArg (M.applyOp f) (funext ih)

theorem sat_msubst (M : Interp) {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : Subs ctx dst) (x : IEnv M dst) (p : Matrix ctx) :
    satM M x (msubst sub p) ↔ satM M (fun j=>ev M x (sub j)) p := by
  induction p with
  | falsum=>rfl
  | equal a b=>simp only [msubst,satM,ev_tsubst]
  | impl a b ha hb=>simp only [msubst,satM,ha,hb]

theorem ev_weak (M : Interp) {k : Nat} {ctx : Fin k→Ty} {s t : Ty}
    (x : IEnv M ctx) (v : M.carrier s) (a : Term ctx t) :
    ev M (push M s v x) (tsubst (weakSub s) a)=ev M x a := by
  rw [ev_tsubst]
  rfl

theorem ev_lift (M : Interp) {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : Subs ctx dst) (x : IEnv M dst) (s : Ty) (v : M.carrier s) :
    (fun j=>ev M (push M s v x) (liftSub s sub j))=
      push M s v (fun j=>ev M x (sub j)) := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · rfl
  · exact ev_weak M x v (sub i)

theorem sat_fsubst (M : Interp) {k n : Nat} {ctx : Fin k→Ty} {dst : Fin n→Ty}
    (sub : Subs ctx dst) (x : IEnv M dst) (p : Formula ctx) :
    sat M x (fsubst sub p) ↔ sat M (fun j=>ev M x (sub j)) p := by
  induction p generalizing n with
  | mat p=>exact sat_msubst M sub x p
  | impl a b ha hb=>simp only [fsubst,sat,ha,hb]
  | all s p ih=>
    simp only [fsubst,sat]
    apply forall_congr'
    intro v
    rw [ih (liftSub s sub) (push M s v x),ev_lift]

theorem sat_weaken (M : Interp) {k : Nat} {ctx : Fin k→Ty} (s : Ty)
    (x : IEnv M ctx) (v : M.carrier s) (p : Formula ctx) :
    sat M (push M s v x) (weaken s p) ↔ sat M x p := by
  rw [weaken,sat_fsubst]
  rfl

theorem ev_inst (M : Interp) {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (x : IEnv M ctx) (t : Term ctx s) :
    (fun j=>ev M x (instSub t j)) = push M s (ev M x t) x := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

theorem sat_instantiate (M : Interp) {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (x : IEnv M ctx) (t : Term ctx s) (p : Formula (PushCtx s ctx)) :
    sat M x (instantiate p t) ↔ sat M (push M s (ev M x t) x) p := by
  rw [instantiate,sat_fsubst,ev_inst]

def Std : Interp := ⟨Car,fun f x=>f.run x⟩
def Cut : Interp := ⟨CutCar,fun f x=>capply f x⟩

theorem ev_std {k : Nat} {ctx : Fin k→Ty} {s : Ty} (x : IEnv Std ctx) (t : Term ctx s) :
    ev Std x t=eval x t := by
  induction t with
  | var=>rfl
  | app f args ih=>exact congrArg f.run (funext ih)

theorem ev_cut {k : Nat} {ctx : Fin k→Ty} {s : Ty} (x : IEnv Cut ctx) (t : Term ctx s) :
    ev Cut x t=ceval x t := by
  induction t with
  | var=>rfl
  | app f args ih=>exact congrArg (capply f) (funext ih)

theorem satM_std {k : Nat} {ctx : Fin k→Ty} (x : IEnv Std ctx) (p : Matrix ctx) :
    satM Std x p ↔ satisfies x p := by
  induction p with
  | falsum=>rfl
  | equal a b=>simp only [satM,satisfies,ev_std]
  | impl a b ha hb=>simp only [satM,satisfies,ha,hb]

theorem satM_cut {k : Nat} {ctx : Fin k→Ty} (x : IEnv Cut ctx) (p : Matrix ctx) :
    satM Cut x p ↔ csatisfies x p := by
  induction p with
  | falsum=>rfl
  | equal a b=>simp only [satM,csatisfies,ev_cut]
  | impl a b ha hb=>simp only [satM,csatisfies,ha,hb]

theorem sat_std {k : Nat} {ctx : Fin k→Ty} (x : IEnv Std ctx) (p : Formula ctx) :
    sat Std x p ↔ truth x p := by
  induction p with
  | mat p=>exact satM_std x p
  | impl a b ha hb=>simp only [sat,truth,ha,hb]
  | all s p ih=>simp only [sat,truth]; exact forall_congr' fun v=>ih (push Std s v x)

theorem sat_cut {k : Nat} {ctx : Fin k→Ty} (x : IEnv Cut ctx) (p : Formula ctx) :
    sat Cut x p ↔ ctruth x p := by
  induction p with
  | mat p=>exact satM_cut x p
  | impl a b ha hb=>simp only [sat,ctruth,ha,hb]
  | all s p ih=>simp only [sat,ctruth]; exact forall_congr' fun v=>ih (push Cut s v x)

def Models (M : Interp) (T : Set Universal) : Prop :=
  ∀ a∈T,∀ x : IEnv M a.ctx,satM M x a.matrix

theorem std_models : Models Std VPVExpanded :=
  fun a ha x=>(satM_std x a.matrix).mpr (expanded_models_std a ha x)

theorem cut_models : Models Cut VPVExpanded :=
  fun a ha x=>(satM_cut x a.matrix).mpr (expanded_models_cut a ha x)

#print axioms ev_tsubst
#print axioms sat_msubst
#print axioms ev_weak
#print axioms ev_lift
#print axioms sat_fsubst
#print axioms sat_weaken
#print axioms ev_inst
#print axioms sat_instantiate
#print axioms ev_std
#print axioms ev_cut
#print axioms satM_std
#print axioms satM_cut
#print axioms sat_std
#print axioms sat_cut
#print axioms std_models
#print axioms cut_models
end
end ATG.GrammarVPVProofSemantics
