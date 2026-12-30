import BoolGraph2573
import PANative2525
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.TwoSorted
open Arithmetic (feval teval)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P
local notation "I0" => expanded_induction A C0
local notation "G" => actualWordGraphs E H (expanded_beta A C0) I0 Q (expanded_length_laws A C0)

inductive BoolOp | and | or | imp

def opD (op:BoolOp) (p q:DFormula):DFormula :=
  match op with
  | .and=>dand p q
  | .or=>dor p q
  | .imp=>.imp p q

def opP (op:BoolOp) (p q:Prop):Prop :=
  match op with
  | .and=>p∧q
  | .or=>p∨q
  | .imp=>p→q

def negChildMap : TS
  | 0=>.var 0
  | j+1=>.var (j+2)

-- A Boolean child's output complemented, other parameters untouched.
def negChild (f:DFormula):DFormula :=
  .ex (dand (substF negChildMap f) (boolD (.var 1) (.neg (.eq (.var 0) (.succ .zero)))))

theorem negChild_eval (f:DFormula) (ρ:A.Env) (v:A.α) (p:Prop)
    (spec:∀x,feval E (Arithmetic.push x ρ) f↔BoolRel A x p):
    feval E (Arithmetic.push v ρ) (negChild f)↔BoolRel A v (¬p) := by
  unfold negChild
  change (∃x,feval E (Arithmetic.push x (Arithmetic.push v ρ)) (dand _ _))↔_
  have h (x:A.α):Arithmetic.envT E (Arithmetic.push x (Arithmetic.push v ρ)) negChildMap=Arithmetic.push x ρ:=by
    funext i;cases i <;> rfl
  simp only [Arithmetic.dand_eval,Arithmetic.substF_eval,h,spec,boolD_eval A P]
  constructor
  · rintro ⟨x,hx,hv⟩
    have he:x=oneA A↔p:=boolRel_one A P _ _ ((spec x).mp hx)
    exact (boolRel_congr A v (not_congr he)).mp hv
  · intro hv
    obtain ⟨x,hx⟩:=boolRel_total A p
    exact ⟨x,(spec x).mpr hx,(boolRel_congr A v (not_congr (boolRel_one A P _ _ hx))).mpr hv⟩

def childNum (n:TS):TS
  | 0=>.var 1
  | j+1=>liftT (liftT (n j))

def countMap : TS
  | 0=>.var 0
  | 1=>.succ (.var 1)
  | j+2=>.var (j+2)

def quantD (all:Bool) (n s:TS) (t:NTerm) (o:PATerm) (child:DFormula):DFormula :=
  .ex (.ex (dand (dand (termD (lift2 n) (lift2 s) t (.var 1))
      (substF countMap (scanGraphD (if all then negChild child else child))))
    (boolD (liftT (liftT o)) (if all then .neg (.eq (.var 0) (.succ .zero)) else .eq (.var 0) (.succ .zero)))))

def binaryOpD (op:BoolOp) (o:PATerm) (a b:DFormula):DFormula :=
  .ex (.ex (dand (dand a b) (boolD (liftT (liftT o))
    (opD op (.eq (.var 1) (.succ .zero)) (.eq (.var 0) (.succ .zero))))))

-- Independent checker compiler. Leaves use arithmetic term/bit/comparison
-- graphs, Boolean connectives evaluate their children, quantifiers execute
-- the actual linear numeric scan of the child's Boolean graph.
def checkD (n s:TS) : Formula→PATerm→DFormula
  | .falsum,o=>boolD o (.neg (.eq .zero .zero))
  | .truth,o=>boolD o (.eq .zero .zero)
  | .eq a b,o=>boolD o (cmpD n s a b false)
  | .le a b,o=>boolD o (cmpD n s a b true)
  | .strEq i j,o=>boolD o (.eq (s i) (s j))
  | .bit t j,o=>boolD o (.ex (dand (termD (liftMap n) (liftMap s) t (.var 0)) (bitD (liftT (s j)) (.var 0))))
  | .not p,o=>.ex (dand (checkD (liftMap n) (liftMap s) p (.var 0)) (boolD (liftT o) (.neg (.eq (.var 0) (.succ .zero)))))
  | .and p q,o=>binaryOpD .and o (checkD (lift2 n) (lift2 s) p (.var 1)) (checkD (lift2 n) (lift2 s) q (.var 0))
  | .or p q,o=>binaryOpD .or o (checkD (lift2 n) (lift2 s) p (.var 1)) (checkD (lift2 n) (lift2 s) q (.var 0))
  | .implies p q,o=>binaryOpD .imp o (checkD (lift2 n) (lift2 s) p (.var 1)) (checkD (lift2 n) (lift2 s) q (.var 0))
  | .someLE t p,o=>quantD false n s t o (checkD (childNum n) (lift2 s) p (.var 0))
  | .allLE t p,o=>quantD true n s t o (checkD (childNum n) (lift2 s) p (.var 0))

theorem local_pow_term (ρ:A.Env) (n s:TS) (t:NTerm) (o:PATerm):
    feval E ρ (termD n s t o)↔teval E ρ o=evalTerm M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t :=
  termD_model E H Q G t n s o ρ

theorem opD_eval (ρ:A.Env) (op:BoolOp) (p q:DFormula):
    feval E ρ (opD op p q)↔opP op (feval E ρ p) (feval E ρ q) := by
  cases op <;> simp [opD,opP,Arithmetic.dand_eval,Arithmetic.dor_eval,Arithmetic.feval]

theorem binaryOpD_eval (ρ:A.Env) (o:PATerm) (op:BoolOp) (a b:DFormula) (p q:Prop)
    (ha:∀x y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) a↔BoolRel A x p)
    (hb:∀x y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) b↔BoolRel A y q):
    feval E ρ (binaryOpD op o a b) ↔ BoolRel A (teval E ρ o) (opP op p q) := by
  unfold binaryOpD
  change (∃x y,feval E (Arithmetic.push y (Arithmetic.push x ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,ha,hb,boolD_eval A P,Arithmetic.liftT_eval,opD_eval A P]
  change (∃x y,(BoolRel A x p∧BoolRel A y q)∧ BoolRel A (teval E ρ o) (opP op (x=oneA A) (y=oneA A)))↔_
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,ho⟩
    rwa [propext (boolRel_one A P _ _ hx),propext (boolRel_one A P _ _ hy)] at ho
  · intro ho
    obtain ⟨x,hx⟩:=boolRel_total A p
    obtain ⟨y,hy⟩:=boolRel_total A q
    refine ⟨x,y,⟨hx,hy⟩,?_⟩
    rwa [propext (boolRel_one A P _ _ hx),propext (boolRel_one A P _ _ hy)]

theorem quantD_eval (ρ:A.Env) (o:PATerm) (all:Bool) (n s:TS) (t:NTerm) (child:DFormula) (p:A.α→Prop)
    (spec:∀i v,feval E (Arithmetic.push v (Arithmetic.push i ρ)) child↔BoolRel A v (p i)):
    feval E ρ (quantD all n s t o child)↔
      BoolRel A (teval E ρ o) (if all then ∀i,leP A i (evalTerm M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t)→p i
        else ∃i,leP A i (evalTerm M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t)∧p i) := by
  classical
  let k:=evalTerm M (Arithmetic.envT E ρ n) (Arithmetic.envT E ρ s) t
  unfold quantD
  change (∃N y,feval E (Arithmetic.push y (Arithmetic.push N ρ)) (dand _ _))↔_
  have he (N y:A.α):Arithmetic.envT E (Arithmetic.push y (Arithmetic.push N ρ)) countMap=Arithmetic.push y (Arithmetic.push (A.succ N) ρ):=by
    funext i;rcases i with _|_|i <;> rfl
  simp only [Arithmetic.dand_eval,local_pow_term A P,Arithmetic.env_lift2,
    Arithmetic.substF_eval,he,boolD_eval A P,Arithmetic.liftT_eval]
  change (∃N y,(N=k∧feval E (Arithmetic.push y (Arithmetic.push (A.succ N) ρ)) (scanGraphD (if all then negChild child else child)))∧_)↔_
  cases all
  · simp only [Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨N,y,⟨rfl,hscan⟩,ho⟩
      have hx:BoolRel A y (∃j,ltP A j (A.succ k)∧p j):=(scan_bool_eval A P child ρ _ _ p spec).mp hscan
      change BoolRel A (teval E ρ o) (y=oneA A) at ho
      rw [propext (boolRel_one A P _ _ hx)] at ho
      simpa only [lt_succ_le A C0] using ho
    · intro h
      have he:BoolRel A (teval E ρ o) (∃j,ltP A j (A.succ k)∧p j):=by simpa only [lt_succ_le A C0] using h
      obtain ⟨y,hy⟩:=boolRel_total A (∃j,ltP A j (A.succ k)∧p j)
      refine ⟨k,y,⟨rfl,(scan_bool_eval A P child ρ _ _ p spec).mpr hy⟩,?_⟩
      change BoolRel A (teval E ρ o) (y=oneA A)
      rwa [propext (boolRel_one A P _ _ hy)]
  · simp only [if_true]
    have spec' (i v:A.α):feval E (Arithmetic.push v (Arithmetic.push i ρ)) (negChild child)↔BoolRel A v (¬p i):=
      negChild_eval A P child _ _ _ (spec i)
    have hforall:(¬∃j,ltP A j (A.succ k)∧¬p j)↔∀i,leP A i k→p i := by
      simp only [lt_succ_le A C0,not_exists,not_and,Classical.not_not]
    constructor
    · rintro ⟨N,y,⟨rfl,hscan⟩,ho⟩
      have hx:BoolRel A y (∃j,ltP A j (A.succ k)∧¬p j):=(scan_bool_eval A P (negChild child) ρ _ _ (fun i=>¬p i) spec').mp hscan
      change BoolRel A (teval E ρ o) (¬y=oneA A) at ho
      rw [propext (boolRel_one A P _ _ hx),propext hforall] at ho
      exact ho
    · intro h
      obtain ⟨y,hy⟩:=boolRel_total A (∃j,ltP A j (A.succ k)∧¬p j)
      refine ⟨k,y,⟨rfl,(scan_bool_eval A P (negChild child) ρ _ _ (fun i=>¬p i) spec').mpr hy⟩,?_⟩
      change BoolRel A (teval E ρ o) (¬y=oneA A)
      rwa [propext (boolRel_one A P _ _ hy),propext hforall]

#print axioms negChild_eval
#print axioms quantD_eval
end ATG.PAResearch.L2573
