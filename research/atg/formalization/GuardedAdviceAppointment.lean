import GuardedAdviceAvoidance
import PaperIAppointmentFair
import PaperIPrefixCNF
import PaperIIIModNative

/-! Instantiation of genuine fair terminal appointments by the actual
advice-program enumeration and the actual raw prefix CNF family of the
fixed modular native scanner. All finite omissions are uniform before
selecting any appointment constants. -/
namespace ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceAvoidance ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.CoordinateResourcePrograms (getS)
open ATGPaperIIIModSyntax ATGPaperIIIModNative
open PaperI.Native PaperI.NativeFormula PaperI.AppointmentFair PaperI.TerminalAmbient
noncomputable section

def codeAt (j : Nat) : AProgram := (Encodable.decode (α:=AProgram) j).getD .empty

theorem codeAt_complete (t : AProgram) : codeAt (Encodable.encode t)=t := by
  simp [codeAt,Encodable.encodek]

def Gen (B q : Nat) := {x : Nat×Bits // x.2.length=2^(x.1^B)+q}
def budget {B q : Nat} (x : Gen B q) := x.val.1
def time {B q : Nat} (x : Gen B q) := T x.val.2.length

def runTerm (p L : Nat) (H : Nat→Nat) {B q : Nat} (j : Nat) (x : Gen B q) (a : Nat→Nat) :=
  getS (runA p H (2^(x.val.1^L)) x.val.2 a (codeAt j))

def evalTerm (p L : Nat) (H : Nat→Nat) {B q : Nat} (j : Nat) (x : Gen B q) (a : List Nat) :=
  runTerm p L H j x (fun i=>a.getD i 0)

def avoid (p L : Nat) (H : Nat→Nat) {B q : Nat} (j : Nat) (x : Gen B q) (a : Nat→Nat) :=
  ¬ModLocal q x.val.2.length (trim x.val.2) (runTerm p L H j x a)

def rawPrefix {B q : Nat} (x : Gen B q) (t : Nat) : Bits :=
  PaperI.PrefixCNF.prefixCNF .search (modCode q).q (markedCode q)
    (host (trim x.val.2) x.val.2.length) t

theorem genuine_advice_appointment_seed (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (C A B L : Nat) (hA : 1≤A) (hAB : A<B) (hBL : B<L) (H : Nat→Nat)
    (hH : ∀ t,1≤t→H (2^(t^L))≤2^(C*t^A)) :
    ∃ x : Nat→Gen B q,∃ ts : Nat→List Nat,
      (∀ i,i≤budget (x i)) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤time (x i)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),avoid p L H j (x i) (fun m=>(ts i).getD m 0)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),
        PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
          (evalTerm p L H j (x i) ((ts i).take (support (codeAt j))))
          (rawPrefix (x i) a)) (time (x i))
          ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0)) := by
  apply fair_simultaneous_seed budget time (fun j=>support (codeAt j))
    (evalTerm p L H) [] rawPrefix (avoid p L H)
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

/-- The fair schedule's finite earlier advice prefix has exactly the
same candidate value as the eventual whole appointed sequence. -/
theorem eval_appointed_candidate (p L : Nat) (H : Nat→Nat) {B q : Nat}
    (j : Nat) (x : Gen B q) (ts : List Nat) :
    evalTerm p L H j x (ts.take (support (codeAt j))) =
      runTerm p L H j x (fun m=>ts.getD m 0) := by
  unfold evalTerm runTerm
  rw [finite_support p H _ _ _ _ (codeAt j)]
  intro m hm
  exact getD_take _ _ hm

#print axioms eval_appointed_candidate
#print axioms codeAt_complete
#print axioms genuine_advice_appointment_seed
end
end ATG.GuardedAdviceAppointment
