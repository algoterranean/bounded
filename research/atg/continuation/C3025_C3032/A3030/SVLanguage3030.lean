import Reflection3030

namespace A3030
open A3014 A3022
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.FullBoundedTransfer2446
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1500000

structure SVSymbol (n:Nat) where
  f:Args n→Nat
  graph:SVGraph f

/-- Every ordinary formed name embeds literally; take dummy zero certificate
    and project by the same formed code, ignoring the certificate input. -/
def formedSV {n:Nat}(c:Code n):SVSymbol n where
  f:=evalCode c
  graph:={
    bound:=z
    test:=.not .falsum
    project:=.app c (fun j=>.var j.succ)
    complete:=fun x=>⟨0,by simp [z,evalTerm,evalCode],by simp [standardEval]⟩
    correct:=fun x w _ _=>rfl }

def cobhamSV {n:Nat}(f:Args n→Nat)(hf:Cobham f):SVSymbol n:=
  formedSV (Classical.choose (cobham_code hf))

theorem cobhamSV_exact {n:Nat}(f:Args n→Nat)(hf:Cobham f)(x:Args n):
    (cobhamSV f hf).f x=f x:=Classical.choose_spec (cobham_code hf) x

def svFunc (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C)
    {n:Nat}(s:SVSymbol n)(x:Fin n→BCar U g):BCar U g:=
  bqrep (fun a=>s.f (fun j=>bchoose (x j) a))
    (sv_graph_closed U g C hs s.f s.graph _ (fun j=>bchoose_rep (x j)))

theorem sv_func_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C)
    {n:Nat}(s:SVSymbol n)(r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):
    svFunc U g C hs s (fun j=>bqrep (r j) (hr j))=
      bqrep (fun a=>s.f (fun j=>r j a)) (sv_graph_closed U g C hs s.f s.graph r hr):=by
  apply (bqrep_eq _ _ _ _).mpr
  have he (j:Fin n):EqU U (bchoose (bqrep (r j) (hr j))) (r j):=
    (bqrep_eq _ _ _ _).mp (bchoose_eq (bqrep (r j) (hr j)))
  have hall:=U.all_list (List.finRange n) (fun j a=>bchoose (bqrep (r j) (hr j)) a=r j a)
    (fun j _=>he j)
  exact U.mono (fun a ha=>congrArg s.f (funext fun j=>ha j (List.mem_finRange j))) hall

theorem sv_func_matches_code (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C)
    {n:Nat}(s:SVSymbol n)(c:Code n)(h:∀ x,s.f x=evalCode c x)(x:Fin n→BCar U g):
    svFunc U g C hs s x=(model U g C).func c x:=by
  apply (bqrep_eq _ _ _ _).mpr
  exact U.mono (fun _ _=>h _) U.whole

inductive SVTerm (n:Nat):Type
  | var:Fin n→SVTerm n
  | app {m:Nat}:SVSymbol m→(Fin m→SVTerm n)→SVTerm n

def svNumerical {n:Nat}:SVTerm n→Args n→Nat
  | .var j,x=>x j
  | .app s ts,x=>s.f (fun j=>svNumerical (ts j) x)

theorem sv_term_rep (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C) {n:Nat}:
    (t:SVTerm n)→(r:Fin n→Bits→Nat)→(hr:∀ j,BRep U g (r j))→
      BRep U g (fun a=>svNumerical t (fun j=>r j a))
  | .var j,r,hr=>hr j
  | .app s ts,r,hr=>sv_graph_closed U g C hs s.f s.graph
      (fun j a=>svNumerical (ts j) (fun k=>r k a)) (fun j=>sv_term_rep U g C hs (ts j) r hr)

def svValue (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C)
    {n:Nat}: SVTerm n→Env (model U g C) n→BCar U g
  | .var j,x=>x j
  | .app s ts,x=>svFunc U g C hs s (fun j=>svValue U g C hs (ts j) x)

theorem sv_value_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C) {n:Nat}:
    (t:SVTerm n)→(r:Fin n→Bits→Nat)→(hr:∀ j,BRep U g (r j))→
    svValue U g C hs t (benv U g C r hr)=
    bqrep (fun a=>svNumerical t (fun j=>r j a)) (sv_term_rep U g C hs t r hr)
  | .var j,r,hr=>rfl
  | .app s ts,r,hr=>by
    change svFunc U g C hs s (fun j=>svValue U g C hs (ts j) (benv U g C r hr))=_
    rw [show (fun j=>svValue U g C hs (ts j) (benv U g C r hr))=
      (fun j=>bqrep (fun a=>svNumerical (ts j) (fun k=>r k a)) (sv_term_rep U g C hs (ts j) r hr))
      from funext (fun j=>sv_value_coord U g C hs (ts j) r hr)]
    exact sv_func_coord U g C hs s _ _

inductive SVOpen (n:Nat):Type
  | falsum
  | eq:SVTerm n→SVTerm n→SVOpen n
  | le:SVTerm n→SVTerm n→SVOpen n
  | not:SVOpen n→SVOpen n
  | and:SVOpen n→SVOpen n→SVOpen n
  | or:SVOpen n→SVOpen n→SVOpen n
  | imp:SVOpen n→SVOpen n→SVOpen n

def svStandard {n:Nat}(x:Args n):SVOpen n→Prop
  | .falsum=>False
  | .eq t s=>svNumerical t x=svNumerical s x
  | .le t s=>svNumerical t x≤svNumerical s x
  | .not p=>¬svStandard x p
  | .and p q=>svStandard x p∧svStandard x q
  | .or p q=>svStandard x p∨svStandard x q
  | .imp p q=>svStandard x p→svStandard x q

def svHolds (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C)
    {n:Nat}(x:Env (model U g C) n):SVOpen n→Prop
  | .falsum=>False
  | .eq t s=>svValue U g C hs t x=svValue U g C hs s x
  | .le t s=>(model U g C).le (svValue U g C hs t x) (svValue U g C hs s x)
  | .not p=>¬svHolds U g C hs x p
  | .and p q=>svHolds U g C hs x p∧svHolds U g C hs x q
  | .or p q=>svHolds U g C hs x p∨svHolds U g C hs x q
  | .imp p q=>svHolds U g C hs x p→svHolds U g C hs x q

theorem sv_open_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C)
    {n:Nat}(p:SVOpen n)(r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):
    svHolds U g C hs (benv U g C r hr) p ↔
      U.mem (fun a=>svStandard (fun j=>r j a) p):=by
  induction p with
  | falsum=>exact ⟨False.elim,U.proper⟩
  | eq t s=>
    simp only [svHolds,svStandard,sv_value_coord]
    exact bqrep_eq _ _ _ _
  | le t s=>
    simp only [svHolds,svStandard,sv_value_coord]
    exact le_coord U g C _ _ _ _
  | not p hp=>simp only [svHolds,svStandard,hp,ATG.PaperII.BoundedSearchTransfer.complement_iff]
  | and p q hp hq=>
    simp only [svHolds,svStandard,hp,hq]
    exact ⟨fun h=>U.inter h.1 h.2,fun h=>⟨U.mono (fun _ x=>x.1) h,U.mono (fun _ x=>x.2) h⟩⟩
  | or p q hp hq=>
    simp only [svHolds,svStandard,hp,hq]
    exact ⟨fun h=>h.elim (fun a=>U.mono (fun _ x=>Or.inl x) a) (fun b=>U.mono (fun _ x=>Or.inr x) b),U.split⟩
  | imp p q hp hq=>
    simp only [svHolds,svStandard,hp,hq]
    exact large_imp U _ _

theorem sv_universal_open (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(hs:StrictAgreement U g C)
    {n:Nat}(p:SVOpen n)(h:∀ x,svStandard x p):∀ x:Env (model U g C) n,svHolds U g C hs x p:=by
  intro x
  let r:=fun j=>bchoose (x j)
  have hr:∀ j,BRep U g (r j):=fun j=>bchoose_rep (x j)
  have he:benv U g C r hr=x:=funext (fun j=>bchoose_eq (x j))
  rw [←he,sv_open_coord]
  exact U.mono (fun _ _=>h _) U.whole

#print axioms cobhamSV_exact
#print axioms sv_func_coord
#print axioms sv_func_matches_code
#print axioms sv_term_rep
#print axioms sv_value_coord
#print axioms sv_open_coord
#print axioms sv_universal_open
end
end A3030
