import BoundaryPIND3614
import BinaryPVBisectionWitness1071
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVSharpSearch1071 ATG.BinaryPVBoundedInduction
open ATG.BinaryPVCNCompiler
noncomputable section
set_option maxHeartbeats 4000000

def openBool3614 {n:Nat}(p:OpenFormula n):Code n:=.compose (sharpTest (.openF p))
theorem openBool_exact3614 {n:Nat}(p:OpenFormula n)(x:Args n):
    evalCode (openBool3614 p) x=boolNum (standardEval x p):=by
  change evalTerm (sharpTest (.openF p)) x=_
  rw [sharpTest_exact]
  congr 1
  exact propext (standard_open p x)

def succBoundary3614 {n:Nat}(p:OpenFormula (n+1)):Term (n+1):=
  .app (ATG.BinaryPVBisectionWitness1071.witness (openBool3614 p)) Term.var

theorem succBoundary_standard3614 {n:Nat}(p:OpenFormula (n+1))(x:Args n)(y:Nat)
    (h0:standardEval (extend 0 x) p)(hy:¬standardEval (extend y x) p):
    let b:=evalTerm (succBoundary3614 p) (extend y x)
    standardEval (extend b x) p∧¬standardEval (extend (b+1) x) p:=by
  classical
  have h0':evalCode (openBool3614 p) (push 0 x)≠0:=by
    rw [openBool_exact3614]; exact fun h=>(boolNum_false _).mp h h0
  have hy':evalCode (openBool3614 p) (push y x)=0:=by
    rw [openBool_exact3614];exact (boolNum_false _).mpr hy
  obtain ⟨_,h1,h2⟩:=ATG.BinaryPVBisectionWitness1071.witness_spec (openBool3614 p) y x h0' hy'
  change evalCode (openBool3614 p) (push (evalCode (ATG.BinaryPVBisectionWitness1071.witness (openBool3614 p)) (push y x)) x)≠0 at h1
  change evalCode (openBool3614 p) (push (evalCode (ATG.BinaryPVBisectionWitness1071.witness (openBool3614 p)) (push y x)+1) x)=0 at h2
  rw [openBool_exact3614] at h1 h2
  change standardEval (push (evalCode (ATG.BinaryPVBisectionWitness1071.witness (openBool3614 p)) (push y x)) x) p∧_
  exact ⟨not_not.mp (fun h=>h1 ((boolNum_false _).mpr h)),(boolNum_false _).mp h2⟩

def succBoundaryLaw3614 {n:Nat}(p:OpenFormula (n+1)):OpenFormula (n+1):=
  .imp (.and (openSub (headMap3614 z) p) (.not p))
    (.and (openSub (headMap3614 (succBoundary3614 p)) p)
      (.not (openSub (headMap3614 (succ (succBoundary3614 p))) p)))

theorem succBoundaryLaw_exact3614 (P:Structure){n:Nat}(p:OpenFormula (n+1))(x:Env P n)(y:P.Carrier):
    Holds P (extend y x) (embedOpen (succBoundaryLaw3614 p))↔
      (Holds P (extend (P.func .zero Fin.elim0) x) (embedOpen p)∧
       ¬Holds P (extend y x) (embedOpen p)→
        let b:=value P (succBoundary3614 p) (extend y x)
        Holds P (extend b x) (embedOpen p)∧
          ¬Holds P (extend (P.func .succ (fun _=>b)) x) (embedOpen p)):=by
  unfold succBoundaryLaw3614
  simp only [embedOpen,Holds,openSub_exact,headMap_exact3614,ATG.BinaryPVGrammarIndependence.zero_value]
  try rfl

theorem succBoundaryLaw_standard3614 {n:Nat}(p:OpenFormula (n+1))(u:Args (n+1)):
    standardEval u (succBoundaryLaw3614 p):=by
  let x:Args n:=fun j=>u j.succ
  let y:Nat:=u 0
  have hu:extend y x=u:=by funext j;cases j using Fin.cases <;> rfl
  rw [←standard_open,←hu,succBoundaryLaw_exact3614]
  intro h
  have h0:standardEval (extend 0 x) p:=(standard_open _ _).mp h.1
  have hy:¬standardEval (extend y x) p:=fun hh=>h.2 ((standard_open _ _).mpr hh)
  obtain ⟨hp,hn⟩:=succBoundary_standard3614 p x y h0 hy
  rw [standard_value]
  exact ⟨(standard_open _ _).mpr hp,fun hh=>hn ((standard_open _ _).mp hh)⟩

theorem open_successor_ind_UOpen3614 {P:Structure}(HU:UOpen P){n:Nat}(p:OpenFormula (n+1))(x:Env P n)
    (h0:Holds P (extend (P.func .zero Fin.elim0) x) (embedOpen p))
    (hs:∀ y:P.Carrier,Holds P (extend y x) (embedOpen p)→
      Holds P (extend (P.func .succ (fun _=>y)) x) (embedOpen p)):
    ∀ y:P.Carrier,Holds P (extend y x) (embedOpen p):=by
  intro y
  classical
  by_contra hy
  have hh:=(succBoundaryLaw_exact3614 P p x y).mp
    (HU _ (succBoundaryLaw_standard3614 p) (extend y x))
  obtain ⟨hb,hn⟩:=hh ⟨h0,hy⟩
  exact hn (hs _ hb)

theorem sharp_successor_ind_UOpen3614 {P:Structure}(HU:UOpen P){n:Nat}(p:Sharp (n+1))(x:Env P n)
    (h0:Holds P (extend (P.func .zero Fin.elim0) x) (bEmbed (sharpB p)))
    (hs:∀ y:P.Carrier,Holds P (extend y x) (bEmbed (sharpB p))→
      Holds P (extend (P.func .succ (fun _=>y)) x) (bEmbed (sharpB p))):
    ∀ y:P.Carrier,Holds P (extend y x) (bEmbed (sharpB p)):=by
  intro y
  apply (sharp_test_model HU p _).mp
  apply open_successor_ind_UOpen3614 HU (OTest p) x
  · exact (sharp_test_model HU p _).mpr h0
  · intro a ha
    exact (sharp_test_model HU p _).mpr (hs a ((sharp_test_model HU p _).mp ha))

#print axioms openBool_exact3614
#print axioms succBoundary_standard3614
#print axioms succBoundaryLaw_exact3614
#print axioms succBoundaryLaw_standard3614
#print axioms open_successor_ind_UOpen3614
#print axioms sharp_successor_ind_UOpen3614
end
end G3510
