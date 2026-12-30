import BinaryPVInheritedInduction

/-! Actual intrinsic binary PV structures for arbitrary (not necessarily
countable) families of represented sequences. The full small numeric
advice hull cannot be identified with the old countable generator hull.
No SAT truth, axiom satisfaction or induction is assumed in the construction. -/
namespace ATG.AdviceNative2431
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVBoundedInduction ATG.BinaryPVBaseAxioms
open ATG.BinaryPVDefiningAxioms Filter
noncomputable section
set_option maxHeartbeats 2000000
abbrev Seq := Nat → Nat

structure Hull where
  U : Ultrafilter Nat
  rep : Seq → Prop
  formed : ∀ {n : Nat} (c : Code n) (r : Fin n → Seq),
    (∀ j, rep (r j)) → rep (fun m => evalCode c (fun j => r j m))

namespace Hull

def Pre (H : Hull) := {s : Seq // H.rep s}
def Same (H : Hull) (a b : Pre H) : Prop :=
  ∀ᶠ i in (H.U : Filter Nat), a.val i = b.val i

def rel (H : Hull) : Setoid H.Pre where
  r := H.Same
  iseqv := ⟨fun a => Filter.Eventually.of_forall (fun _ => rfl),
    fun h => h.mono (fun _ he => he.symm),
    fun h₁ h₂ => (h₁.and h₂).mono (fun _ h => h.1.trans h.2)⟩

def Carrier (H : Hull) := Quotient H.rel
def qmk (H : Hull) (r : Seq) (h : H.rep r) : H.Carrier :=
  Quotient.mk H.rel ⟨r,h⟩
def pick (H : Hull) (x : H.Carrier) : H.Pre := Quotient.out x

theorem pick_mk (H : Hull) (x : H.Carrier) :
    H.qmk (H.pick x).val (H.pick x).property = x := Quotient.out_eq x

theorem mk_eq (H : Hull) (r s : Seq) (hr : H.rep r) (hs : H.rep s) :
    H.qmk r hr = H.qmk s hs ↔ (∀ᶠ i in (H.U : Filter Nat), r i = s i) :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

theorem pick_coord (H : Hull) (r : Seq) (hr : H.rep r) :
    ∀ᶠ i in (H.U : Filter Nat), (H.pick (H.qmk r hr)).val i = r i :=
  (H.mk_eq _ _ _ _).mp (H.pick_mk _)

def model (H : Hull) : Structure where
  Carrier := H.Carrier
  func := fun c xs =>
    H.qmk (fun i => evalCode c (fun j => (H.pick (xs j)).val i))
      (H.formed c (fun j => (H.pick (xs j)).val) (fun j => (H.pick (xs j)).property))
  le := fun a b => ∀ᶠ i in (H.U : Filter Nat), (H.pick a).val i ≤ (H.pick b).val i

def env (H : Hull) {n : Nat} (r : Fin n → Seq) (hr : ∀ j, H.rep (r j)) :
    Env H.model n := fun j => H.qmk (r j) (hr j)

theorem env_pick (H : Hull) {n : Nat} (x : Env H.model n) :
    H.env (fun j => (H.pick (x j)).val) (fun j => (H.pick (x j)).property) = x :=
  funext (fun j => H.pick_mk (x j))

theorem func_coord (H : Hull) {n : Nat} (c : Code n) (r : Fin n → Seq)
    (hr : ∀ j, H.rep (r j)) :
    H.model.func c (H.env r hr) =
      H.qmk (fun i => evalCode c (fun j => r j i)) (H.formed c r hr) := by
  apply (H.mk_eq _ _ _ _).mpr
  have hh : ∀ᶠ i in (H.U : Filter Nat), ∀ j : Fin n,
      (H.pick (H.qmk (r j) (hr j))).val i = r j i :=
    Filter.eventually_all.mpr (fun j => H.pick_coord (r j) (hr j))
  exact hh.mono (fun i hi => congrArg (evalCode c) (funext hi))

theorem le_coord (H : Hull) (r s : Seq) (hr : H.rep r) (hs : H.rep s) :
    H.model.le (H.qmk r hr) (H.qmk s hs) ↔
      (∀ᶠ i in (H.U : Filter Nat), r i ≤ s i) := by
  change (∀ᶠ i in (H.U : Filter Nat), (H.pick (H.qmk r hr)).val i ≤
    (H.pick (H.qmk s hs)).val i) ↔ _
  apply Filter.eventually_congr
  exact ((H.pick_coord r hr).and (H.pick_coord s hs)).mono (fun _ h => by rw [h.1,h.2])

theorem term_rep (H : Hull) :
    {n : Nat} → (t : Term n) → (r : Fin n → Seq) → (∀ j, H.rep (r j)) →
      H.rep (fun i => evalTerm t (fun j => r j i))
  | _,.var j,r,hr => hr j
  | _,.app c ts,r,hr => H.formed c
      (fun j i => evalTerm (ts j) (fun k => r k i))
      (fun j => H.term_rep (ts j) r hr)

theorem value_coord (H : Hull) :
    {n : Nat} → (t : Term n) → (r : Fin n → Seq) → (hr : ∀ j, H.rep (r j)) →
      value H.model t (H.env r hr) =
        H.qmk (fun i => evalTerm t (fun j => r j i)) (H.term_rep t r hr)
  | _,.var j,r,hr => rfl
  | _,.app c ts,r,hr => by
    change H.model.func c (fun j => value H.model (ts j) (H.env r hr)) = _
    rw [show (fun j => value H.model (ts j) (H.env r hr)) =
      (fun j => H.qmk (fun i => evalTerm (ts j) (fun k => r k i)) (H.term_rep (ts j) r hr)) from
       funext (fun j => H.value_coord (ts j) r hr)]
    exact H.func_coord c _ _

theorem open_coord (H : Hull) {n : Nat} (p : OpenFormula n) (r : Fin n → Seq)
    (hr : ∀ j, H.rep (r j)) :
    Holds H.model (H.env r hr) (embedOpen p) ↔
      (∀ᶠ i in (H.U : Filter Nat), standardEval (fun j => r j i) p) := by
  induction p with
  | falsum => exact ⟨False.elim,Filter.eventually_const.mp⟩
  | eq a b => simp only [embedOpen,Holds,standardEval,H.value_coord]; exact H.mk_eq _ _ _ _
  | le a b => simp only [embedOpen,Holds,standardEval,H.value_coord]; exact H.le_coord _ _ _ _
  | not p ih => simp only [embedOpen,Holds,standardEval,ih,Ultrafilter.eventually_not]
  | and p q hp hq => simp only [embedOpen,Holds,standardEval,hp,hq,Filter.eventually_and]
  | or p q hp hq => simp only [embedOpen,Holds,standardEval,hp,hq,Ultrafilter.eventually_or]
  | imp p q hp hq => simp only [embedOpen,Holds,standardEval,hp,hq,Ultrafilter.eventually_imp]

theorem universal_open (H : Hull) {n : Nat} (p : OpenFormula n)
    (hp : ∀ x : Args n, standardEval x p) (x : Env H.model n) :
    Holds H.model x (embedOpen p) := by
  rw [← H.env_pick x,H.open_coord]
  exact Filter.Eventually.of_forall (fun i => hp _)

theorem base_axioms (H : Hull)
    (hPIND : ∀ {n : Nat} (p : OpenFormula (n+1)) (x : Env H.model n),
      Holds H.model x (pind p)) {n : Nat} (p : Form n) (hp : Ax p) :
    ∀ x : Env H.model n, Holds H.model x p := by
  cases hp with
  | base p hp => exact H.universal_open p (basic_standard p hp)
  | term t => exact H.universal_open _ (termAxiom_standard t)
  | «notation» g h0 h1 b p hp => exact H.universal_open _ (notationAxioms_standard g h0 h1 b p hp)
  | «induction» p => exact hPIND p

#print axioms pick_mk
#print axioms mk_eq
#print axioms func_coord
#print axioms le_coord
#print axioms term_rep
#print axioms value_coord
#print axioms open_coord
#print axioms universal_open
#print axioms base_axioms
end Hull
end
end ATG.AdviceNative2431
