import GuardedAdviceModel
import GuardedTargetProgram
import GuardedAdviceAppointment

/-! Actual omitted modular prefix and genuine terminal appointments in
one named advice-resource hull. The prefix CNF function is a parameter
of the seed only, not an extra hull function or oracle. -/
namespace ATG.GuardedAdviceSeedModel
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceAppointment
open ATG.GuardedResourcePrograms ATG.GuardedAdviceAvoidance ATG.GuardedAdviceEncoding
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv)
open ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.AppointmentFair PaperI.AppointmentSeed PaperI.TerminalAmbient
noncomputable section

def liftG : GProgram→AProgram
  | .base=>.base
  | .input=>.input
  | .zero=>.zero
  | .one=>.one
  | .empty=>.empty
  | .nilN=>.nilN
  | .nilS=>.nilS
  | .add a b=>.add (liftG a) (liftG b)
  | .mul a b=>.mul (liftG a) (liftG b)
  | .len a=>.len (liftG a)
  | .consN a b=>.consN (liftG a) (liftG b)
  | .consS a b=>.consS (liftG a) (liftG b)
  | .select t p a b=>.select t p (liftG a) (liftG b)
  | .comp p a b c=>.comp p (liftG a) (liftG b) (liftG c)
  | .primePrefix a b=>.primePrefix (liftG a) (liftG b)
  | .nativePrefix E a b=>.nativePrefix E (liftG a) (liftG b)

theorem liftG_run (m : Nat) (H : Nat→Nat) (n : Nat) (X : Bits) (a : Nat→Nat) (g : GProgram) :
    runA m H n X a (liftG g)=run m H n X g := by
  induction g <;> simp_all [runA,run,liftG]

def seed (p L : Nat) (H : Nat→Nat) {B q : Nat}
    (x : Nat→Gen B q) (ts : Nat→List Nat) : AdviceSeed :=
  ⟨p,fun i=>2^((x i).val.1^L),H,fun i=>(x i).val.2,fun i j=>(ts i).getD j 0⟩

theorem seed_runTerm (p L : Nat) (H : Nat→Nat) {B q : Nat}
    (x : Nat→Gen B q) (ts : Nat→List Nat) (i j : Nat) :
    sr (seed p L H x ts) (codeAt j) i=runTerm p L H j (x i) (fun m=>(ts i).getD m 0) := rfl

theorem named_advice (G : AdviceSeed) (j : Nat) :
    (emb G).num (namedNum G (.advice j))=ofSeq (fun i=>G.advice i j) := rfl

theorem named_input (G : AdviceSeed) :
    (emb G).str (inputStr G)=ofStrings (fun i=>trim (G.input i)) := rfl

def rProg (B L q : Nat) : AProgram := liftG (targetTerm B L q)
def tProg (B L q : Nat) : AProgram := .add .one (.mul (liftG (GuardedAdviceEncoding.constN 24)) (rProg B L q))

theorem rProg_eventual (p L : Nat) (H : Nat→Nat) {B q : Nat}
    (x : Nat→Gen B q) (ts : Nat→List Nat)
    (hb : 1≤B) (hBL : B<L) (hx : ∀ i,i≤budget (x i)) :
    ∀ᶠ i in (U : Filter Nat),nr (seed p L H x ts) (rProg B L q) i=(x i).val.2.length := by
  apply (eventually_above (max q 2)).mono
  intro i hi
  have ht : 2 ≤ (x i).val.1 := by
    have h : i ≤ (x i).val.1 := hx i
    omega
  have hq : q < (x i).val.1 := by
    have h : i ≤ (x i).val.1 := hx i
    omega
  have hfit := (ATG.GuardedRationalScales.target_guard (b:=1) (e:=1) (B:=B) (L:=L) (t:=(x i).val.1) (q:=q)
    hb hBL (by simpa using hBL) ht hq (by simpa using ht)).1
  change getN (runA p H (2^((x i).val.1^L)) (x i).val.2 (fun j=>(ts i).getD j 0)
    (liftG (targetTerm B L q)))=(x i).val.2.length
  rw [liftG_run,targetTerm_at _ _ _ _ _ _ _ (by omega) (hfit.trans (by omega))]
  exact (x i).property.symm

theorem tProg_eventual (p L : Nat) (H : Nat→Nat) {B q : Nat}
    (x : Nat→Gen B q) (ts : Nat→List Nat)
    (hb : 1≤B) (hBL : B<L) (hx : ∀ i,i≤budget (x i)) :
    ∀ᶠ i in (U : Filter Nat),nr (seed p L H x ts) (tProg B L q) i=time (x i) := by
  apply (rProg_eventual p L H x ts hb hBL hx).mono
  intro i hi
  unfold tProg nr execute
  simp only [runA,liftG_run,GuardedAdviceEncoding.constN_run,getN]
  change 1+24*nr (seed p L H x ts) (rProg B L q) i=T (x i).val.2.length
  rw [hi]
  rfl

theorem actual_omission (G : AdviceSeed) (q : Nat) (hq : 0<q) (r : AProgram)
    (hfail : ∀ t : AProgram,∀ᶠ i in (U : Filter Nat),
      ¬ModLocal q (nr G r i) (trim (G.input i)) (sr G t i)) :
    ¬Holds (hull G) (fun _=>namedNum G r) (fun _=>inputStr G) (MOD q) := by
  rintro ⟨z,hz⟩
  let t := sName G z
  have he := (actual_absolute G _ _ _).mp hz
  let nr' : NR := fun _ i=>nr G r i
  let sr' : SR := push (sr G t) (fun _ i=>trim (G.input i))
  have hn : Nrep nr'=(emb G).nImage (fun _=>namedNum G r) := rfl
  have hs : Srep sr'=(emb G).sImage (push z (fun _=>inputStr G)) := by
    funext j
    cases j with
    | zero=>exact sName_den G z
    | succ j=>rfl
  rw [←hn,←hs,bounded_los] at he
  have hh : ∀ᶠ i in (U : Filter Nat),ModLocal q (nr G r i) (trim (G.input i)) (sr G t i) :=
    he.mono fun i hi=>(matrix_semantics q hq _ _).mp hi
  exact (Ultrafilter.eventually_not (f:=U)).mp (hfail t) hh

/-- The actual common seed theorem works for any prescribed coordinate
prefix-CNF input family; the omission theorem does not depend on how
terminal inputs are selected. This allows the exact uniform padded
internal emitter to be used rather than a nonuniform standard CNF. -/
theorem genuine_seed_for (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (C A B L : Nat) (hA : 1≤A) (hAB : A<B) (hBL : B<L) (H : Nat→Nat)
    (hH : ∀ t,1≤t→H (2^(t^L))≤2^(C*t^A)) (P : Gen B q→Nat→Bits) :
    ∃ x : Nat→Gen B q,∃ ts : Nat→List Nat,
      (∀ i,i≤budget (x i)) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤time (x i)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),avoid p L H j (x i) (fun m=>(ts i).getD m 0)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),
        PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
          (GuardedAdviceAppointment.evalTerm p L H j (x i) ((ts i).take (support (codeAt j)))) (P (x i) a))
          (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0)) := by
  apply fair_simultaneous_seed budget time (fun j=>support (codeAt j))
    (GuardedAdviceAppointment.evalTerm p L H) [] P (avoid p L H)
  intro k
  obtain ⟨t₀,h⟩ := actual_uniform_advice_avoidance p q hpq C A B L hA hAB hBL H hH
    (fun j : Fin k=>codeAt j.val)
  let t:=max t₀ k
  obtain ⟨X,hX,hfail⟩ := h t (le_max_left _ _)
  let x : Gen B q := ⟨(t,X),hX⟩
  refine ⟨x,le_max_right _ _,?_⟩
  intro a ha j hj
  unfold avoid runTerm
  change ¬ModLocal q X.length (trim X) (getS (runA p H (2^(t^L)) X a (codeAt j)))
  rw [hX]
  exact hfail ⟨j,hj⟩ a (fun m=>by
    have hh:=ha m
    change a m≤T X.length at hh
    simpa [hX] using hh)

theorem seed_omission (p L : Nat) (H : Nat→Nat) {B q : Nat} (hq : 0<q)
    (x : Nat→Gen B q) (ts : Nat→List Nat) (hb : 1≤B) (hBL : B<L)
    (hx : ∀ i,i≤budget (x i))
    (hfail : ∀ j,∀ᶠ i in (U : Filter Nat),avoid p L H j (x i) (fun m=>(ts i).getD m 0)) :
    let G := seed p L H x ts
    ¬Holds (hull G) (fun _=>namedNum G (rProg B L q)) (fun _=>inputStr G) (MOD q) := by
  dsimp only
  apply actual_omission _ q hq
  intro t
  have h := hfail (Encodable.encode t)
  have hr := rProg_eventual p L H x ts hb hBL hx
  apply (h.and hr).mono
  intro i hi
  rw [hi.2]
  have h' := hi.1
  unfold avoid at h'
  rw [←seed_runTerm,codeAt_complete] at h'
  exact h'

/-- Each actual candidate term has a genuine ambient appointment on
its own value, not on a different or earlier approximating code.
The four coordinate inputs and the chosen number denote their actual
ambient quotient values. -/
theorem seed_ambient_appointment (p L : Nat) (H : Nat→Nat) {B q : Nat}
    (x : Nat→Gen B q) (ts : Nat→List Nat) (P : Gen B q→Nat→Bits)
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (GuardedAdviceAppointment.evalTerm p L H j (x i) ((ts i).take (support (codeAt j)))) (P (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0))
    (A : AProgram) :
    let G := seed p L H x ts
    let t := fun i=>(ts i).getD (slot (fun j=>support (codeAt j)) (Encodable.encode A)) 0
    AmbientSelected (sDen G A) (ofStrings fun i=>P (x i) 0)
      (ofStrings fun i=>P (x i) (time (x i)))
      (ofStrings fun i=>P (x i) (t i-1)) (ofStrings fun i=>P (x i) (t i))
      (ofSeq fun i=>time (x i)) (ofSeq t) (ofSeq fun i=>t i-1) := by
  dsimp only
  apply selected_los
  apply (hsel (Encodable.encode A)).mono
  intro i hi
  rw [eval_appointed_candidate,←seed_runTerm,codeAt_complete] at hi
  exact hi

#print axioms liftG_run
#print axioms seed_runTerm
#print axioms named_advice
#print axioms named_input
#print axioms rProg_eventual
#print axioms tProg_eventual
#print axioms actual_omission
#print axioms genuine_seed_for
#print axioms seed_omission
#print axioms seed_ambient_appointment
end
end ATG.GuardedAdviceSeedModel
