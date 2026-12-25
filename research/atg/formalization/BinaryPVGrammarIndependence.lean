import BinaryPVProof
import BinaryPVConcreteBridge

/-! Literal binary PV grammar independence in the actual formed numerical
language and classical first-order calculus. The models are the standard
natural numbers and genuine polynomial binary-length cut. -/
namespace ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms ATG.BinaryPVConcreteBridge
open ATG.BinaryPVCompositional ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 1500000

theorem zero_value (M:Structure){n:Nat}(x:Env M n):
    value M z x=M.func .zero Fin.elim0:=by
  change M.func .zero (fun j=>value M (Fin.elim0 j) x)=_
  congr 1;funext j;exact Fin.elim0 j

theorem one_value (M:Structure){n:Nat}(x:Env M n):
    value M one x=M.func .succ (fun _=>M.func .zero Fin.elim0):=by
  change M.func .succ (fun _=>value M z x)=_
  rw [zero_value]

theorem parent_env (M:Structure){n:Nat}(x:Env M n)(y:M.Carrier):
    envSub M (extend y x) (Fin.cases (ms (.var 0) one) (fun j=>.var j.succ))=
      extend (M.func .msp ![y,M.func .succ (fun _=>M.func .zero Fin.elim0)]) x:=by
  funext j
  cases j using Fin.cases
  · change M.func .msp (fun k=>value M (![.var 0,one] k) (extend y x))=_
    congr 1
    funext k
    cases k using Fin.cases
    · rfl
    · rename_i l
      rw [Fin.eq_zero l]
      exact one_value M _
  · rfl

theorem pind_standard {n:Nat}(p:OpenFormula (n+1))(x:Args n):
    Holds standardStructure x (pind p):=by
  change Holds standardStructure x (pindBase p) →
    (∀ y:Nat,Holds standardStructure (extend y x) (pindParent p)→
      Holds standardStructure (extend y x) (embedOpen p))→
    ∀ y:Nat,Holds standardStructure (extend y x) (embedOpen p)
  intro h0 hs y
  have hb:standardEval (push 0 x) p:=by
    have he:=(holds_instance standardStructure (embedOpen p) z x).mp h0
    exact (standard_open p _).mp he
  have hstep:∀ y:Nat, standardEval (push (y/2) x) p→standardEval (push y x) p:=by
    intro a ha
    apply (standard_open p _).mp
    apply hs a
    apply (holds_subst standardStructure _ _ _).mpr
    rw [parent_env]
    exact (standard_open p _).mpr ha
  apply (standard_open p _).mpr
  by_contra hn
  obtain ⟨w,_,hw,hpar⟩:=failed_halving (fun a=>standardEval (push a x) p) hb y hn
  exact hw (hstep w hpar)

theorem cut_zero_one :
    cutStructure.func .zero Fin.elim0=zeroB ∧
    cutStructure.func .succ (fun _=>cutStructure.func .zero Fin.elim0)=oneB:=by
  constructor
  · exact zeroB_source.symm
  · rw [show cutStructure.func .zero Fin.elim0=ATG.BinaryPVGrammarBits.magnitude ATG.CanonicalStrings.canonicalCut.zero from cutZero]
    rw [show cutStructure.func .succ (fun _=>ATG.BinaryPVGrammarBits.magnitude ATG.CanonicalStrings.canonicalCut.zero)=
      ATG.BinaryPVGrammarBits.magnitude ATG.CanonicalStrings.canonicalCut.one from cutOne]
    apply Subtype.ext;rfl

theorem pind_cut {n:Nat}(p:OpenFormula (n+1))(x:BArgs n):
    Holds cutStructure x (pind p):=by
  change Holds cutStructure x (pindBase p) →
    (∀ y:BNum,Holds cutStructure (extend y x) (pindParent p)→
      Holds cutStructure (extend y x) (embedOpen p))→
    ∀ y:BNum,Holds cutStructure (extend y x) (embedOpen p)
  intro h0 hs
  have hb:cutEval (pushB zeroB x) p:=by
    have he:=(holds_instance cutStructure (embedOpen p) z x).mp h0
    rw [zero_value,cut_zero_one.1] at he
    exact (cut_open p _).mp he
  have hstep:∀ y:BNum,cutEval (pushB (halfB y) x) p→cutEval (pushB y x) p:=by
    intro y hy
    apply (cut_open p _).mp
    apply hs y
    apply (holds_subst cutStructure _ _ _).mpr
    rw [parent_env,cut_zero_one.2]
    change Holds cutStructure (extend (cutCode .msp ![y,oneB]) x) (embedOpen p)
    rw [←halfB_source]
    exact (cut_open p _).mpr hy
  intro y
  exact (cut_open p _).mpr (cut_open_PIND p x hb hstep y)

theorem standard_axioms {n:Nat}(p:Form n)(hp:Ax p):∀ x:Env standardStructure n,Holds standardStructure x p:=by
  cases hp with
  | base p hp=>intro x;exact (standard_open p x).mpr (basic_standard p hp x)
  | term t=>intro x;exact (standard_open _ x).mpr (termAxiom_standard t x)
  | «notation» g h0 h1 b p hp=>intro x;exact (standard_open p x).mpr (notationAxioms_standard g h0 h1 b p hp x)
  | «induction» p=>exact pind_standard p

theorem cut_axioms {n:Nat}(p:Form n)(hp:Ax p):∀ x:Env cutStructure n,Holds cutStructure x p:=by
  cases hp with
  | base p hp=>intro x;exact (cut_open p x).mpr (basic_cut p hp x)
  | term t=>intro x;exact (cut_open _ x).mpr (termAxiom_cut t x)
  | «notation» g h0 h1 b p hp=>intro x;exact (cut_open p x).mpr (notationAxioms_cut g h0 h1 b p hp x)
  | «induction» p=>exact pind_cut p

def Provable (p:Form 0):Prop:=Derives [] p

theorem independence (p:Form 0)(hs:Holds standardStructure Fin.elim0 p)(hc:¬Holds cutStructure Fin.elim0 p):
    ¬Provable p∧¬Provable (.not p):=by
  constructor
  · intro h
    exact hc (sound cutStructure cut_axioms h Fin.elim0 (by intro _ h;cases h))
  · intro h
    exact (sound standardStructure standard_axioms h Fin.elim0 (by intro _ h;cases h)) hs

theorem Ntotal_independent : ¬Provable Ntotal∧¬Provable (.not Ntotal):=
  independence _ Ntotal_standard Ntotal_cut
theorem Nfail_independent : ¬Provable Nfail∧¬Provable (.not Nfail):=
  independence _ Nfail_standard Nfail_cut
theorem Ntree_independent : ¬Provable Ntree∧¬Provable (.not Ntree):=
  independence _ Ntree_standard Ntree_cut

#print axioms zero_value
#print axioms one_value
#print axioms parent_env
#print axioms pind_standard
#print axioms cut_zero_one
#print axioms pind_cut
#print axioms standard_axioms
#print axioms cut_axioms
#print axioms independence
#print axioms Ntotal_independent
#print axioms Nfail_independent
#print axioms Ntree_independent
end
end ATG.BinaryPVGrammarIndependence
