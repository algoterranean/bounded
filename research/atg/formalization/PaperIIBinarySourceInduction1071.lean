import PaperIIBinarySourceTerms1071
import BinaryPVBisectionWitness1071

/-! Actual represented binary-source polynomial induction, using
formed halving-edge witnesses rather than arbitrary pointwise choice.
Generic witness transfer is reusable for sharply bounded ordinary IND. -/
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000
namespace ATG.PaperII.BinarySourceInduction1071
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinarySourceTerms1071
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCNCompiler (boolNum_true boolNum_false)
open ATG.BinaryPVSharpSearch1071
noncomputable section
abbrev Bits:=PaperI.Native.Bits

def rpush {n:Nat}(z:Bits→Nat)(r:Fin n→Bits→Nat):Fin (n+1)→Bits→Nat:=Fin.cases z r
theorem rpush_rep (U:Large Bits)(g:Nat→Routine){n:Nat}
    (z:Bits→Nat)(r:Fin n→Bits→Nat)(hz:BRep U g z)(hr:∀ j,BRep U g (r j)):
    ∀ j,BRep U g (rpush z r j):=by
  intro j;cases j using Fin.cases
  · exact hz
  · exact hr _
theorem rpush_env (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (z:Bits→Nat)(r:Fin n→Bits→Nat)(hz:BRep U g z)(hr:∀ j,BRep U g (r j)):
    benv U g C (rpush z r) (rpush_rep U g z r hz hr)=extend (bqrep z hz) (benv U g C r hr):=by
  funext j;cases j using Fin.cases <;> rfl
theorem rpush_at {n:Nat}(z:Bits→Nat)(r:Fin n→Bits→Nat)(a:Bits):
    (fun j=>rpush z r j a)=extend (z a) (fun j=>r j a):=by
  funext j;cases j using Fin.cases <;> rfl

def Coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}(p:Form n):Prop:=
  ∀ (r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)),
    Holds (model U g C) (benv U g C r hr) p↔U.mem (fun a=>Holds standardStructure (fun j=>r j a) p)

theorem open_coord_std (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}(p:OpenFormula n):
    Coord U g C (embedOpen p):=by
  intro r hr
  refine (open_coord U g C p r hr).trans ?_
  constructor <;> intro h <;> apply U.mono _ h <;> intro a ha
  · exact (standard_open p _).mpr ha
  · exact (standard_open p _).mp ha

def zeroRep (U:Large Bits)(g:Nat→Routine)(C:BClosed U g):BRep U g (fun _=>0):=
  C 0 .zero Fin.elim0 (fun j=>Fin.elim0 j)
def oneRep (U:Large Bits)(g:Nat→Routine)(C:BClosed U g):BRep U g (fun _=>1):=
  C 0 (.compose one) Fin.elim0 (fun j=>Fin.elim0 j)
theorem zero_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g):
    (model U g C).func .zero Fin.elim0=bqrep (fun _=>0) (zeroRep U g C):=by
  have h:=func_coord U g C .zero Fin.elim0 (fun j=>Fin.elim0 j)
  have he:(fun j:Fin 0=>bqrep (Fin.elim0 j : Bits→Nat) (Fin.elim0 j))=
      (Fin.elim0:Fin 0→BCar U g):=by funext j;exact Fin.elim0 j
  rw [he] at h
  exact h
theorem one_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g):
    (model U g C).func .succ (fun _=>(model U g C).func .zero Fin.elim0)=
      bqrep (fun _=>1) (oneRep U g C):=by
  rw [zero_coord]
  exact func_coord U g C .succ (fun _=>fun _=>0) (fun _=>zeroRep U g C)

theorem induction_of_witness (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (p:Form (n+1))(los:Coord U g C p)(W:Code (n+1))(par chi:Code 1)
    (spec:∀ (x:Args n)(y:Nat),Holds standardStructure (extend (0:Nat) x) p→
      ¬Holds standardStructure (extend y x) p→
      let w:=evalCode W (push y x)
      Holds standardStructure (extend (evalCode par (fun _=>w)) x) p ∧
      ¬Holds standardStructure (extend (evalCode chi (fun _=>w)) x) p)
    (x:Env (model U g C) n)
    (h0:Holds (model U g C) (extend ((model U g C).func .zero Fin.elim0) x) p)
    (hs:∀ w:(model U g C).Carrier,
      Holds (model U g C) (extend ((model U g C).func par (fun _=>w)) x) p→
      Holds (model U g C) (extend ((model U g C).func chi (fun _=>w)) x) p):
    ∀ y:(model U g C).Carrier,Holds (model U g C) (extend y x) p:=by
  intro y
  by_contra hy
  let r:=fun j=>bchoose (x j)
  have hr:∀ j,BRep U g (r j):=fun j=>bchoose_rep (x j)
  have hx:benv U g C r hr=x:=funext (fun j=>bchoose_eq (x j))
  let Y:=bchoose y
  have hY:BRep U g Y:=bchoose_rep y
  have hyEq:bqrep Y hY=y:=bchoose_eq y
  rw [←hx,zero_coord,←rpush_env] at h0
  have h0':= (los _ _).mp h0
  rw [←hx,←hyEq,←rpush_env] at hy
  have hy':= (ATG.PaperII.BoundedSearchTransfer.complement_iff U _).mpr (fun hh=>hy ((los _ _).mpr hh))
  let w:=fun a=>evalCode W (push (Y a) (fun j=>r j a))
  have hw:BRep U g w:=by
    have h:=C _ W (rpush Y r) (rpush_rep U g Y r hY hr)
    have he:w=(fun a=>evalCode W (fun j=>rpush Y r j a)):=by funext a;rw [rpush_at];rfl
    rw [he];exact h
  let V:=bqrep w hw
  have hlarge:U.mem (fun a=>Holds standardStructure (extend (evalCode par (fun _=>w a)) (fun j=>r j a)) p ∧
      ¬Holds standardStructure (extend (evalCode chi (fun _=>w a)) (fun j=>r j a)) p):=by
    apply U.mono _ (U.inter h0' hy')
    intro a ha
    exact spec (fun j=>r j a) (Y a)
      (by simpa only [rpush_at] using ha.1) (by simpa only [rpush_at] using ha.2)
  let P:=fun a=>evalCode par (fun _=>w a)
  let Q:=fun a=>evalCode chi (fun _=>w a)
  have hP:BRep U g P:=C _ par (fun _=>w) (fun _=>hw)
  have hQ:BRep U g Q:=C _ chi (fun _=>w) (fun _=>hw)
  have hp:Holds (model U g C) (extend ((model U g C).func par (fun _=>V)) x) p:=by
    rw [←hx,show (model U g C).func par (fun _=>V)=bqrep P hP from func_coord U g C par _ _,←rpush_env]
    apply (los _ _).mpr
    exact U.mono (fun a ha=>by simpa only [rpush_at] using ha.1) hlarge
  have hq:=hs V hp
  rw [←hx,show (model U g C).func chi (fun _=>V)=bqrep Q hQ from func_coord U g C chi _ _,←rpush_env] at hq
  exact U.not_both ((los _ _).mp hq) (U.mono (fun a ha=>by simpa only [rpush_at] using ha.2) hlarge)

def halfCode:Code 1:=.compose (ms (.var 0) one)
def idCode:Code 1:=.compose (.var 0)

theorem source_pind (U:Large Bits)(g:Nat→Routine)(C:BClosed U g){n:Nat}
    (p:OpenFormula (n+1))(x:Env (model U g C) n):
    Holds (model U g C) x (pind p):=by
  let P:=model U g C
  intro h0 hs
  have hb: Holds P (extend (P.func .zero Fin.elim0) x) (embedOpen p):=by
    have he:=(holds_instance P (embedOpen p) z x).mp h0
    rwa [zero_value] at he
  refine induction_of_witness U g C (embedOpen p) (open_coord_std U g C p)
    (BinaryPVHalvingWitness1071.witness (.compose (testOpen p))) halfCode idCode ?_ x hb ?_
  · intro xs y h0 hy
    have ha:evalCode (.compose (testOpen p)) (push 0 xs)≠0:=by
      change evalTerm (testOpen p) _≠0
      rw [testOpen_exact]
      exact fun hz=> (boolNum_false _).mp hz ((standard_open p _).mp h0)
    have hn:evalCode (.compose (testOpen p)) (push y xs)=0:=by
      change evalTerm (testOpen p) _=0
      rw [testOpen_exact]
      exact (boolNum_false _).mpr (fun h=>hy ((standard_open p _).mpr h))
    have hw:=BinaryPVHalvingWitness1071.witness_spec (.compose (testOpen p)) xs ha y hn
    dsimp only at hw ⊢
    obtain ⟨_,hBad,hPar⟩:=hw
    refine ⟨(standard_open p _).mpr ?_,fun h=>?_⟩
    · change evalTerm (testOpen p) _≠0 at hPar
      rw [testOpen_exact] at hPar
      exact Classical.byContradiction (fun hn=>hPar ((boolNum_false _).mpr hn))
    · change evalTerm (testOpen p) _=0 at hBad
      rw [testOpen_exact] at hBad
      exact ((boolNum_false _).mp hBad) ((standard_open p _).mp h)
  · intro w hw
    have hchild:P.func idCode (fun _=>w)=w:=by
      have h:=func_coord U g C idCode (fun _=>bchoose w) (fun _=>bchoose_rep w)
      rw [bchoose_eq w] at h
      exact h.trans (bchoose_eq w)
    have hparent:P.func halfCode (fun _=>w)=P.func .msp ![w,P.func .succ (fun _=>P.func .zero Fin.elim0)]:=by
      rw [one_coord]
      rw [←bchoose_eq w]
      rw [func_coord U g C halfCode _ _]
      rw [show (![bqrep (bchoose w) (bchoose_rep w),bqrep (fun _=>1) (oneRep U g C)] : Fin 2→BCar U g)=
        (fun j=>bqrep (![bchoose w,fun _=>1] j) (by fin_cases j <;> first | exact bchoose_rep w | exact oneRep U g C)) by
          funext j;fin_cases j <;> rfl]
      rw [func_coord U g C .msp]
      apply (bqrep_eq _ _ _ _).mpr
      exact U.mono (fun _ _=>rfl) U.whole
    rw [hchild]
    apply hs w
    apply (holds_subst P _ _ _).mpr
    rw [parent_env,←hparent]
    exact hw

#print axioms rpush_env
#print axioms rpush_at
#print axioms open_coord_std
#print axioms induction_of_witness
#print axioms source_pind
end
end ATG.PaperII.BinarySourceInduction1071
