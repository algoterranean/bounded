import GuardedModuloCompilerTheory

/-! Transition from two separated stretched-log powers to a polynomially
related host and hard input: host 2^(2t), hard raw length 2^t+q.
This permits a genuinely arbitrary subpower cap, without changing the
advice-program grammar or terminal compiler. -/
namespace ATG.GuardedSquareSeed
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.BoundedSelectorEval
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceSeedModel
open ATG.GuardedAdviceAppointment ATG.GuardedAdviceEncoding
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv)
open ATGPaperIIIModSyntax ATGPaperIIIModTheory
open PaperI.Native PaperI.NativeFormula PaperI.AppointmentFair PaperI.AppointmentSeed PaperI.TerminalAmbient
noncomputable section
set_option maxHeartbeats 1000000

abbrev SGen (q : Nat) := Gen 1 q

def sqHost {q : Nat} (x : SGen q) := 2^(2*budget x)
def sqRun (p : Nat) (H : Nat→Nat) {q : Nat} (j : Nat) (x : SGen q) (a : Nat→Nat) :=
  getS (runA p H (sqHost x) x.val.2 a (codeAt j))
def sqEval (p : Nat) (H : Nat→Nat) {q : Nat} (j : Nat) (x : SGen q) (a : List Nat) :=
  sqRun p H j x (fun i=>a.getD i 0)
def sqAvoid (p : Nat) (H : Nat→Nat) {q : Nat} (j : Nat) (x : SGen q) (a : Nat→Nat) :=
  ¬ModLocal q x.val.2.length (trim x.val.2) (sqRun p H j x a)

def sqSeed (p : Nat) (H : Nat→Nat) {q : Nat} (x : Nat→SGen q) (ts : Nat→List Nat) : AdviceSeed :=
  ⟨p,fun i=>sqHost (x i),H,fun i=>(x i).val.2,fun i j=>(ts i).getD j 0⟩

def sqTargetFormula (q : Nat) : Formula :=
  (existsN (free 1) fun v=>
    PaperI.NativeFormula.and (eq (add (mul v v) (numeral 2)) (free 1))
      (eq (add v (numeral q)) (free 0))) 0

def sqRProg (q : Nat) : AProgram :=
  .select (.var 0) (sqTargetFormula q) (.consN .base .nilN) .nilS
def sqTProg (q : Nat) : AProgram :=
  .add .one (.mul (liftG (constN 24)) (sqRProg q))

theorem sqTarget_exact (q : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (sqTargetFormula q) ↔
      ∃ v≤(show Nat from n 1),v*v+2=n 1 ∧ v+q=n 0 := by
  simp [sqTargetFormula,existsN,PaperI.NativeFormula.and,eq,free,add,mul,numeral,Eval,push,
    TwoSorted.evalTerm,listModel,eval_natTerm_expanded]

theorem sqR_run (G : AdviceSeed) (q t i : Nat) (hh : G.host i=2^(2*t)) (hfit : 2^t+q≤2^(2*t)+2) :
    nr G (sqRProg q) i=2^t+q := by
  let n := 2^(2*t)
  let N : Nat→Nat := fun j=>([n+2] : List Nat).getD j 0
  let S : Nat→List Bool := fun _=>[]
  change select (.var 0) (sqTargetFormula q) (numEnv (Value.nums [G.host i+2])) (strEnv (Value.strs []))=_
  rw [hh]
  change select (.var 0) (sqTargetFormula q) N S=_
  have hp : (2^t:Nat)*(2^t)=n := by dsimp [n];rw [←pow_add];congr 1;omega
  have hex : Eval raw N S (.someLE (.var 0) (sqTargetFormula q)) := by
    change ∃ w,w≤n+2 ∧ Eval listModel (push w N) S (sqTargetFormula q)
    refine ⟨2^t+q,hfit,?_⟩
    exact (sqTarget_exact q _ _).mpr ⟨2^t,by change 2^t≤n+2;omega,by change 2^t*2^t+2=n+2;rw [hp],rfl⟩
  have hc:=select_correct _ _ _ _ hex
  let r := select (.var 0) (sqTargetFormula q) N S
  change Eval listModel (push r N) S _ at hc
  obtain ⟨v,_,hv,hr⟩ := (sqTarget_exact q _ _).mp hc
  change v*v+2=n+2 at hv
  change v+q=r at hr
  have hev : v=2^t := by
    apply Nat.pow_left_inj (by decide : 2≠0) |>.mp
    simp only [pow_two]
    omega
  change r=2^t+q
  rw [←hr,hev]

theorem sqR_eventual (p : Nat) (H : Nat→Nat) {q : Nat} (x : Nat→SGen q) (ts : Nat→List Nat)
    (hx : ∀ i,i≤budget (x i)) :
    ∀ᶠ i in (U : Filter Nat),nr (sqSeed p H x ts) (sqRProg q) i=(x i).val.2.length := by
  apply (eventually_above (q+2)).mono
  intro i hi
  let t:=budget (x i)
  have ht : q+2<t := hi.trans_le (hx i)
  have hq : q≤2^t := by exact (by omega : q≤t).trans (Nat.lt_pow_self (by decide : 1<2)).le
  have ht1 : 1≤t := by omega
  have hfit : 2^t+q≤2^(2*t)+2 := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤2*t by omega)
    rw [pow_succ] at h
    omega
  rw [sqR_run (sqSeed p H x ts) q t i rfl hfit]
  have hlen: (x i).val.2.length=2^((x i).val.1^1)+q := (x i).property
  simpa [t,budget] using hlen.symm

theorem sqT_eventual (p : Nat) (H : Nat→Nat) {q : Nat} (x : Nat→SGen q) (ts : Nat→List Nat)
    (hx : ∀ i,i≤budget (x i)) :
    ∀ᶠ i in (U : Filter Nat),nr (sqSeed p H x ts) (sqTProg q) i=time (x i) := by
  apply (sqR_eventual p H x ts hx).mono
  intro i hi
  unfold sqTProg nr execute
  simp only [runA,liftG_run,GuardedAdviceEncoding.constN_run,getN]
  change 1+24*nr (sqSeed p H x ts) (sqRProg q) i=T (x i).val.2.length
  rw [hi];rfl

theorem sq_eval_appointment (p : Nat) (H : Nat→Nat) {q : Nat} (j : Nat) (x : SGen q) (ts : List Nat) :
    sqEval p H j x (ts.take (support (codeAt j))) =
      sqRun p H j x (fun m=>ts.getD m 0) := by
  unfold sqEval sqRun
  rw [finite_support p H _ _ _ _ (codeAt j)]
  intro m hm
  exact getD_take _ _ hm

theorem sqRun_seed (p : Nat) (H : Nat→Nat) {q : Nat}
    (x : Nat→SGen q) (ts : Nat→List Nat) (j i : Nat) :
    sr (sqSeed p H x ts) (codeAt j) i=sqRun p H j (x i) (fun m=>(ts i).getD m 0) := rfl

/-- Finite actual circuit/source avoidance obligation for the polynomial
host scale. This is discharged by the separate arbitrary-subpower lower
bound, not by assuming a seed or an unconstrained source family. -/
def SquareFinite (p q : Nat) (H : Nat→Nat) : Prop :=
    ∀ k,∃ x : SGen q,k≤budget x ∧
      ∀ a : Nat→Nat,(∀ j,a j≤time x)→∀ j<k,sqAvoid p H j x a

theorem sq_genuine_seed (p q : Nat) (H : Nat→Nat) (hf : SquareFinite p q H)
    (P : SGen q→Nat→Bits) :
    ∃ x : Nat→SGen q,∃ ts : Nat→List Nat,
      (∀ i,i≤budget (x i)) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤time (x i)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),sqAvoid p H j (x i) (fun m=>(ts i).getD m 0)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),
        PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
          (sqEval p H j (x i) ((ts i).take (support (codeAt j)))) (P (x i) a))
          (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0)) :=
  fair_simultaneous_seed budget time (fun j=>support (codeAt j)) (sqEval p H) [] P (sqAvoid p H) hf

theorem sq_omission (p : Nat) (H : Nat→Nat) {q : Nat} (hq : 0<q)
    (x : Nat→SGen q) (ts : Nat→List Nat) (hx : ∀ i,i≤budget (x i))
    (hfail : ∀ j,∀ᶠ i in (U : Filter Nat),sqAvoid p H j (x i) (fun m=>(ts i).getD m 0)) :
    let G := sqSeed p H x ts
    ¬Holds (hull G) (fun _=>namedNum G (sqRProg q)) (fun _=>inputStr G) (MOD q) := by
  dsimp only
  apply actual_omission _ q hq
  intro t
  have h := hfail (Encodable.encode t)
  apply (h.and (sqR_eventual p H x ts hx)).mono
  intro i hi
  rw [hi.2]
  have h' := hi.1
  unfold sqAvoid at h'
  rw [←sqRun_seed,codeAt_complete] at h'
  exact h'

theorem sq_ambient_appointment (p : Nat) (H : Nat→Nat) {q : Nat}
    (x : Nat→SGen q) (ts : Nat→List Nat) (P : SGen q→Nat→Bits)
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (sqEval p H j (x i) ((ts i).take (support (codeAt j)))) (P (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0))
    (A : AProgram) :
    let G := sqSeed p H x ts
    let t := fun i=>(ts i).getD (slot (fun j=>support (codeAt j)) (Encodable.encode A)) 0
    AmbientSelected (sDen G A) (ofStrings fun i=>P (x i) 0)
      (ofStrings fun i=>P (x i) (time (x i)))
      (ofStrings fun i=>P (x i) (t i-1)) (ofStrings fun i=>P (x i) (t i))
      (ofSeq fun i=>time (x i)) (ofSeq t) (ofSeq fun i=>t i-1) := by
  dsimp only
  apply selected_los
  apply (hsel (Encodable.encode A)).mono
  intro i hi
  rw [sq_eval_appointment,←sqRun_seed,codeAt_complete] at hi
  exact hi

#print axioms sqTarget_exact
#print axioms sqR_run
#print axioms sqR_eventual
#print axioms sqT_eventual
#print axioms sq_eval_appointment
#print axioms sqRun_seed
#print axioms sq_genuine_seed
#print axioms sq_omission
#print axioms sq_ambient_appointment
end
end ATG.GuardedSquareSeed
