import PaperIIBinaryStructure1071
import BinaryPVGrammarIndependence
/-! Actual binary function and term coordinate laws on the represented
canonical-word quotient. All open source axioms transfer from actual
standard truth once the intrinsic operation code closure holds; PIND
is separate because its universal hypotheses require represented
failed-parent witnesses rather than arbitrary existential choice. -/
namespace ATG.PaperII.BinarySourceTerms1071
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVGrammarIndependence ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms
open ATG.BinaryPVProof
noncomputable section
set_option maxHeartbeats 1000000
abbrev Bits:=PaperI.Native.Bits

theorem term_rep (U:Large Bits)(g:Nat→Routine)(C:BClosed U g):
    {n:Nat}→(t:Term n)→(r:Fin n→Bits→Nat)→(hr:∀ j,BRep U g (r j))→
      BRep U g (fun a=>evalTerm t (fun j=>r j a))
  | _,.var j,r,hr=>hr j
  | _,.app c ts,r,hr=>C _ c (fun j a=>evalTerm (ts j) (fun k=>r k a)) (fun j=>term_rep U g C (ts j) r hr)

def benv (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):Env (model U g C) n:=
  fun j=>bqrep (r j) (hr j)

theorem value_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g):
    {n:Nat}→(t:Term n)→(r:Fin n→Bits→Nat)→(hr:∀ j,BRep U g (r j))→
    value (model U g C) t (benv U g C r hr)=
    bqrep (fun a=>evalTerm t (fun j=>r j a)) (term_rep U g C t r hr)
  | _,.var j,r,hr=>rfl
  | _,.app c ts,r,hr=>by
    change (model U g C).func c (fun j=>value (model U g C) (ts j) (benv U g C r hr))=_
    rw [show (fun j=>value (model U g C) (ts j) (benv U g C r hr))=
      (fun j=>bqrep (fun a=>evalTerm (ts j) (fun k=>r k a)) (term_rep U g C (ts j) r hr)) from funext (fun j=>value_coord U g C (ts j) r hr)]
    exact func_coord U g C c _ _

theorem open_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (p:OpenFormula n)(r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):
    Holds (model U g C) (benv U g C r hr) (embedOpen p) ↔
      U.mem (fun a=>standardEval (fun j=>r j a) p):=by
  induction p with
  | falsum=>exact ⟨False.elim,U.proper⟩
  | eq a b=>
    simp only [embedOpen,Holds,standardEval,value_coord]
    exact bqrep_eq _ _ _ _
  | le a b=>
    simp only [embedOpen,Holds,standardEval,value_coord]
    exact le_coord U g C _ _ _ _
  | not p ih=>simp only [embedOpen,Holds,standardEval,ih,ATG.PaperII.BoundedSearchTransfer.complement_iff]
  | and p q hp hq=>
    simp only [embedOpen,Holds,standardEval,hp,hq]
    exact ⟨fun h=>U.inter h.1 h.2,fun h=>⟨U.mono (fun _ x=>x.1) h,U.mono (fun _ x=>x.2) h⟩⟩
  | or p q hp hq=>
    simp only [embedOpen,Holds,standardEval,hp,hq]
    exact ⟨fun h=>h.elim (fun a=>U.mono (fun _ x=>Or.inl x) a) (fun b=>U.mono (fun _ x=>Or.inr x) b),U.split⟩
  | imp p q hp hq=>
    simp only [embedOpen,Holds,standardEval,hp,hq]
    exact large_imp U _ _

theorem universal_open (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (p:OpenFormula n)(hs:∀ x:Args n,standardEval x p):
    ∀ x:Env (model U g C) n,Holds (model U g C) x (embedOpen p):=by
  intro x
  let r:=fun j=>bchoose (x j)
  have hr:∀ j,BRep U g (r j):=fun j=>bchoose_rep (x j)
  have he:benv U g C r hr=x:=funext (fun j=>bchoose_eq (x j))
  rw [←he,open_coord]
  exact U.mono (fun _ _=>hs _) U.whole

theorem noninduction_axioms (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    (hPIND:∀ {n:Nat}(p:OpenFormula (n+1))(x:Env (model U g C) n),
      Holds (model U g C) x (pind p)):
    ∀ {n:Nat}(p:Form n),Ax p→∀ x:Env (model U g C) n,Holds (model U g C) x p:=by
  intro n p hp
  cases hp with
  | base p hp=>exact universal_open U g C p (basic_standard p hp)
  | term t=>exact universal_open U g C _ (termAxiom_standard t)
  | «notation» g0 h0 h1 b p hp=>exact universal_open U g C _ (notationAxioms_standard g0 h0 h1 b p hp)
  | «induction» p=>exact hPIND p

#print axioms term_rep
#print axioms value_coord
#print axioms open_coord
#print axioms universal_open
#print axioms noninduction_axioms
end
end ATG.PaperII.BinarySourceTerms1071
