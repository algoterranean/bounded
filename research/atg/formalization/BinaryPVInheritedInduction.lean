import BinaryPVBoundedInduction

/-! Ordinary induction for bounded formulas, in both genuine binary
models. This includes the inherited sharply bounded induction scheme
of the published Jeřábek presentation. -/
namespace ATG.BinaryPVInheritedInduction
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVCut
open ATG.BinaryPVProof ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarIndependence ATG.BinaryPVBoundedInduction
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1500000

def succB (y:BNum):BNum:=cutCode .succ (fun _=>y)
theorem succB_seq (y:Nat→Nat)(hy:Retained y):
    succB (ofRetained y hy)=ofRetained (fun i=>y i+1) (retained_succ hy):=by
  apply Subtype.ext
  change (cutCode .succ (fun _=>ofRetained y hy)).val=_
  rw [cutCode_seq]
  rfl

theorem failed_succ (A:Nat→Prop)(h0:A 0)(y:Nat)(hy:¬A y):∃ w,w+1≤y∧A w∧¬A (w+1):=by
  induction y with
  | zero=>exact (hy h0).elim
  | succ y ih=>
    by_cases h:A y
    · exact ⟨y,le_rfl,h,hy⟩
    · obtain ⟨w,hw,ha,hb⟩:=ih h;exact ⟨w,by omega,ha,hb⟩

theorem bounded_ordinary_cut {n:Nat}(p:BForm (n+1))(x:BArgs n)
    (h0:Holds cutStructure (extend zeroB x) (bEmbed p))
    (hs:∀ y:BNum,Holds cutStructure (extend y x) (bEmbed p)→Holds cutStructure (extend (succB y) x) (bEmbed p)):
    ∀ y:BNum,Holds cutStructure (extend y x) (bEmbed p):=by
  classical
  intro Y
  by_contra hn
  let xr:=fun j=>rep (x j).val
  have hx:∀ j,Retained (xr j):=fun j=>retained_rep (x j)
  have he:x=tenv xr hx:=env_represent x
  rw [he] at h0 hs hn
  let y:=rep Y.val
  have hy:Retained y:=retained_rep Y
  have hY:Y=ofRetained y hy:=Subtype.ext (rep_exact _).symm
  rw [hY,extend_tenv] at hn
  change Holds cutStructure (extend (ofRetained (fun _=>0) (retained_const 0)) (tenv xr hx)) (bEmbed p) at h0
  rw [extend_tenv] at h0
  have hb:∀ᶠ i in (U:Filter Nat),Holds standardStructure (push 0 (fun j=>xr j i)) (bEmbed p):=
    ((bounded_los p _ _).mp h0).mono fun i hi=>by simpa only [BinaryPVOpenInduction.push_at] using hi
  have hbad:∀ᶠ i in (U:Filter Nat),¬Holds standardStructure (push (y i) (fun j=>xr j i)) (bEmbed p):=
    (Ultrafilter.eventually_not.mpr (fun h=>hn ((bounded_los p _ _).mpr h))).mono fun i hi=>by
      simpa only [BinaryPVOpenInduction.push_at] using hi
  have hw:∀ᶠ i in (U:Filter Nat),∃ w,w+1≤y i∧Holds standardStructure (push w (fun j=>xr j i)) (bEmbed p)∧
      ¬Holds standardStructure (push (w+1) (fun j=>xr j i)) (bEmbed p):=
    (hb.and hbad).mono fun i hi=>failed_succ _ hi.1 _ hi.2
  obtain ⟨w,hw⟩:=(eventually_exists_choice _).mp hw
  have hwr:Retained w:=retained_down hy (hw.mono fun i hi=>by omega)
  have hgood:Holds cutStructure (extend (ofRetained w hwr) (tenv xr hx)) (bEmbed p):=by
    rw [extend_tenv]
    exact (bounded_los p _ _).mpr (hw.mono fun i hi=>by simpa only [BinaryPVOpenInduction.push_at] using hi.2.1)
  have hnxt:=hs (ofRetained w hwr) hgood
  rw [succB_seq,extend_tenv] at hnxt
  have ht:=(bounded_los p _ _).mp hnxt
  exact Filter.eventually_const.mp ((ht.and hw).mono fun i hi=>hi.2.2.2 (by simpa only [BinaryPVOpenInduction.push_at] using hi.1))

def ordinaryParent {n:Nat}(p:BForm (n+1)):Form (n+1):=
  subst (Fin.cases (succ (.var 0)) (fun j=>.var j.succ)) (bEmbed p)
def ordinaryIND {n:Nat}(p:BForm (n+1)):Form n:=
  .imp (instanceOf (bEmbed p) z)
    (.imp (.all (.imp (bEmbed p) (ordinaryParent p))) (.all (bEmbed p)))

theorem successor_env (M:Structure){n:Nat}(x:Env M n)(y:M.Carrier):
    envSub M (extend y x) (Fin.cases (succ (.var 0)) (fun j=>.var j.succ))=
      extend (M.func .succ (fun _=>y)) x:=by
  funext j;cases j using Fin.cases <;>rfl

theorem ordinary_standard {n:Nat}(p:BForm (n+1))(x:Args n):
    Holds standardStructure x (ordinaryIND p):=by
  intro h0 hs y
  induction y with
  | zero=>exact (holds_instance standardStructure _ z x).mp h0
  | succ y ih=>
    have h:=(holds_subst standardStructure _ _ _).mp (hs y ih)
    rw [successor_env] at h;exact h

theorem ordinary_cut {n:Nat}(p:BForm (n+1))(x:BArgs n):
    Holds cutStructure x (ordinaryIND p):=by
  intro h0 hs
  apply bounded_ordinary_cut p x
  · have h:=(holds_instance cutStructure _ z x).mp h0
    rw [zero_value,cut_zero_one.1] at h;exact h
  · intro y hy
    have h:=(holds_subst cutStructure _ _ _).mp (hs y hy)
    rw [successor_env] at h
    exact h

def closeAll : {n:Nat}→Form n→Form 0
  | 0,p=>p
  | n+1,p=>closeAll (.all p)

theorem closeAll_true (M:Structure):{n:Nat}→(p:Form n)→
    (∀ x:Env M n,Holds M x p)→Holds M Fin.elim0 (closeAll p)
  | 0,p,h=>h _
  | n+1,p,h=>closeAll_true M (.all p) (fun x y=>h (extend y x))

/-- A conservative proof-theoretic upper envelope: permit all term-bounded
ordinary induction, hence in particular each sharply bounded instance.
Any ordinary first-order proof from these extra closed axioms is a
finite derivation with these axioms as assumptions. -/
def Extra (p:Form 0):Prop:=∃ (n:Nat) (q:BForm (n+1)),p=closeAll (ordinaryIND q)
def ExtendedProvable (p:Form 0):Prop:=∃ Γ:List (Form 0),(∀ q∈Γ,Extra q)∧Derives Γ p

theorem extended_independent (p:Form 0)(hs:Holds standardStructure Fin.elim0 p)(hc:¬Holds cutStructure Fin.elim0 p):
    ¬ExtendedProvable p∧¬ExtendedProvable (.not p):=by
  constructor
  · rintro ⟨Γ,hΓ,h⟩
    apply hc
    apply sound cutStructure cut_axioms h Fin.elim0
    intro q hq
    obtain ⟨n,r,rfl⟩:=hΓ q hq
    exact closeAll_true cutStructure _ (ordinary_cut r)
  · rintro ⟨Γ,hΓ,h⟩
    apply (sound standardStructure standard_axioms h Fin.elim0 ?_) hs
    intro q hq
    obtain ⟨n,r,rfl⟩:=hΓ q hq
    exact closeAll_true standardStructure _ (ordinary_standard r)

open ATG.BinaryPVConcreteBridge
theorem Ntotal_extended_independent:¬ExtendedProvable Ntotal∧¬ExtendedProvable (.not Ntotal):=
  extended_independent _ Ntotal_standard Ntotal_cut
theorem Nfail_extended_independent:¬ExtendedProvable Nfail∧¬ExtendedProvable (.not Nfail):=
  extended_independent _ Nfail_standard Nfail_cut
theorem Ntree_extended_independent:¬ExtendedProvable Ntree∧¬ExtendedProvable (.not Ntree):=
  extended_independent _ Ntree_standard Ntree_cut

#print axioms succB_seq
#print axioms failed_succ
#print axioms bounded_ordinary_cut
#print axioms successor_env
#print axioms ordinary_standard
#print axioms ordinary_cut
#print axioms closeAll_true
#print axioms extended_independent
#print axioms Ntotal_extended_independent
#print axioms Nfail_extended_independent
#print axioms Ntree_extended_independent
end
end ATG.BinaryPVInheritedInduction
