import BinaryPVFormation

/-! Literal open binary PV formulas, genuine pointwise semantics, and
open polynomial induction in the binary length cut. The first failed
halving-chain descendant is chosen at each standard coordinate and has
no greater bit length than the represented counterexample. -/
namespace ATG.BinaryPVOpenInduction
open ATG.BinaryPVCut ATG.BinaryPVFormation
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1000000

abbrev BArgs (n:Nat):=Fin n→BNum

inductive OpenFormula (n:Nat) where
  | falsum
  | eq (a b:Term n)
  | le (a b:Term n)
  | not (p:OpenFormula n)
  | and (p q:OpenFormula n)
  | or (p q:OpenFormula n)
  | imp (p q:OpenFormula n)

def standardEval {n:Nat}(x:Args n):OpenFormula n→Prop
  | .falsum=>False
  | .eq a b=>evalTerm a x=evalTerm b x
  | .le a b=>evalTerm a x≤evalTerm b x
  | .not p=>¬standardEval x p
  | .and p q=>standardEval x p∧standardEval x q
  | .or p q=>standardEval x p∨standardEval x q
  | .imp p q=>standardEval x p→standardEval x q

def cutEval {n:Nat}(x:BArgs n):OpenFormula n→Prop
  | .falsum=>False
  | .eq a b=>cutTerm a x=cutTerm b x
  | .le a b=>leM (cutTerm a x).val (cutTerm b x).val
  | .not p=>¬cutEval x p
  | .and p q=>cutEval x p∧cutEval x q
  | .or p q=>cutEval x p∨cutEval x q
  | .imp p q=>cutEval x p→cutEval x q

theorem cutEval_los {n:Nat}(p:OpenFormula n)(x:Fin n→Nat→Nat)(hx:∀j,Retained (x j)):
    cutEval (fun j=>ofRetained (x j) (hx j)) p ↔
      ∀ᶠ i in (U:Filter Nat),standardEval (fun j=>x j i) p :=by
  induction p with
  | falsum=>exact ⟨False.elim,Filter.eventually_const.mp⟩
  | eq a b=>
    change (cutTerm a _=cutTerm b _) ↔ _
    have he:(cutTerm a (fun j=>ofRetained (x j) (hx j))=cutTerm b (fun j=>ofRetained (x j) (hx j))) ↔
        ((cutTerm a (fun j=>ofRetained (x j) (hx j))).val=(cutTerm b (fun j=>ofRetained (x j) (hx j))).val):=
      ⟨congrArg Subtype.val,Subtype.ext⟩
    rw [he,cutTerm_seq,cutTerm_seq,seq_eq]
    rfl
  | le a b=>simp only [cutEval,standardEval,cutTerm_seq,leM_seq]
  | not p ih=>simp only [cutEval,standardEval,ih,Ultrafilter.eventually_not]
  | and p q hp hq=>simp only [cutEval,standardEval,hp,hq,Filter.eventually_and]
  | or p q hp hq=>simp only [cutEval,standardEval,hp,hq,Ultrafilter.eventually_or]
  | imp p q hp hq=>simp only [cutEval,standardEval,hp,hq,Ultrafilter.eventually_imp]

theorem env_represent {n:Nat}(x:BArgs n):
    x=(fun j=>ofRetained (rep (x j).val) (retained_rep (x j))):=by
  funext j
  apply Subtype.ext
  exact (rep_exact (x j).val).symm

theorem universal_open_transfer {n:Nat}(p:OpenFormula n)
    (h:∀ x:Args n,standardEval x p):∀ x:BArgs n,cutEval x p:=by
  intro x
  rw [env_represent x]
  exact (cutEval_los p _ _).mpr (Filter.Eventually.of_forall fun i=>h _)

def pushB {n:Nat}(y:BNum)(x:BArgs n):BArgs (n+1):=Fin.cases y x
def pushS {n:Nat}(y:Nat→Nat)(x:Fin n→Nat→Nat):Fin (n+1)→Nat→Nat:=Fin.cases y x

theorem retained_push {n:Nat}(y:Nat→Nat)(x:Fin n→Nat→Nat)(hy:Retained y)
    (hx:∀j,Retained (x j)):∀j,Retained (pushS y x j):=by
  intro j
  cases j using Fin.cases
  · exact hy
  · exact hx _

theorem push_env {n:Nat}(y:Nat→Nat)(x:Fin n→Nat→Nat)(hy:Retained y)(hx:∀j,Retained (x j)):
    pushB (ofRetained y hy) (fun j=>ofRetained (x j) (hx j))=
      (fun j=>ofRetained (pushS y x j) (retained_push y x hy hx j)):=by
  funext j
  cases j using Fin.cases <;> apply Subtype.ext <;> rfl

theorem push_at {n:Nat}(y:Nat→Nat)(x:Fin n→Nat→Nat)(i:Nat):
    (fun j=>pushS y x j i)=push (y i) (fun j=>x j i):=by
  funext j
  cases j using Fin.cases <;> rfl

theorem push_los {n:Nat}(p:OpenFormula (n+1))(y:Nat→Nat)(x:Fin n→Nat→Nat)
    (hy:Retained y)(hx:∀j,Retained (x j)):
    cutEval (pushB (ofRetained y hy) (fun j=>ofRetained (x j) (hx j))) p↔
      ∀ᶠ i in (U:Filter Nat),standardEval (push (y i) (fun j=>x j i)) p:=by
  rw [push_env]
  simpa only [push_at] using cutEval_los p (pushS y x) (retained_push y x hy hx)

def zeroB : BNum:=ofRetained (fun _=>0) (retained_const 0)

def halfB (y:BNum):BNum:=
  ofRetained (fun i=>rep y.val i/2)
    (retained_down (retained_rep y) (Filter.Eventually.of_forall fun i=>Nat.div_le_self _ _))

theorem halfB_seq (y:Nat→Nat)(hy:Retained y):
    halfB (ofRetained y hy)=ofRetained (fun i=>y i/2)
      (retained_down hy (Filter.Eventually.of_forall fun i=>Nat.div_le_self _ _)):=by
  apply Subtype.ext
  apply (seq_eq _ _).mpr
  exact ((seq_eq _ _).mp (rep_exact (ofSeq y))).mono (fun i hi=>congrArg (fun n:Nat=>n/2) hi)

/-- Pure standard finite arithmetic fact used at each coordinate. -/
theorem failed_halving (A:Nat→Prop)(h0:A 0)(y:Nat)(hy:¬A y):
    ∃ w,w≤y ∧ ¬A w ∧ A (w/2):=by
  classical
  induction y using Nat.strong_induction_on with
  | h y ih=>
    by_cases h:A (y/2)
    · exact ⟨y,le_rfl,hy,h⟩
    · have hp:0<y:=Nat.pos_of_ne_zero (fun he=>hy (he.symm ▸ h0))
      obtain ⟨w,hw,ha,hb⟩:=ih (y/2) (by omega) h
      exact ⟨w,by omega,ha,hb⟩

/-- Literal open PIND: base, every halving-parent implication, then every
retained binary number. This is an actual model theorem, not an assumed
induction consequence of the universal defining equations. -/
theorem cut_open_PIND {n:Nat}(p:OpenFormula (n+1))(x:BArgs n)
    (h0:cutEval (pushB zeroB x) p)
    (hs:∀ y:BNum,cutEval (pushB (halfB y) x) p→cutEval (pushB y x) p):
    ∀ y:BNum,cutEval (pushB y x) p:=by
  classical
  intro y
  by_contra hy
  let xr:Fin n→Nat→Nat:=fun j=>rep (x j).val
  have hx:∀j,Retained (xr j):=fun j=>retained_rep (x j)
  have he:x=fun j=>ofRetained (xr j) (hx j):=env_represent x
  rw [he] at h0 hs hy
  let yr:=rep y.val
  have hyr:Retained yr:=retained_rep y
  have hey:y=ofRetained yr hyr:=Subtype.ext (rep_exact y.val).symm
  rw [hey] at hy
  have hb:∀ᶠ i in (U:Filter Nat),standardEval (push 0 (fun j=>xr j i)) p:=
    (push_los p (fun _=>0) xr (retained_const 0) hx).mp h0
  have hn:∀ᶠ i in (U:Filter Nat),¬standardEval (push (yr i) (fun j=>xr j i)) p:=
    Ultrafilter.eventually_not.mpr (fun h=>hy ((push_los p yr xr hyr hx).mpr h))
  have hw:∀ᶠ i in (U:Filter Nat),∃ w,w≤yr i∧
      ¬standardEval (push w (fun j=>xr j i)) p∧
      standardEval (push (w/2) (fun j=>xr j i)) p:=
    (hb.and hn).mono fun i hi=>failed_halving _ hi.1 _ hi.2
  obtain ⟨w,hw⟩:=(eventually_exists_choice _).mp hw
  have hwr:Retained w:=retained_down hyr (hw.mono fun i hi=>hi.1)
  let W:=ofRetained w hwr
  have hbad:¬cutEval (pushB W (fun j=>ofRetained (xr j) (hx j))) p:=by
    intro hh
    have hyes:∀ᶠ i in (U:Filter Nat),standardEval (push (w i) (fun j=>xr j i)) p:=
      (push_los p w xr hwr hx).mp hh
    exact Filter.eventually_const.mp ((hyes.and hw).mono fun _ hi=>hi.2.2.1 hi.1)
  have hparent:cutEval (pushB (halfB W) (fun j=>ofRetained (xr j) (hx j))) p:=by
    unfold W
    rw [halfB_seq]
    exact (push_los p _ xr _ hx).mpr (hw.mono fun _ hi=>hi.2.2)
  exact hbad (hs W hparent)

#print axioms cutEval_los
#print axioms universal_open_transfer
#print axioms push_los
#print axioms failed_halving
#print axioms cut_open_PIND
end
end ATG.BinaryPVOpenInduction
