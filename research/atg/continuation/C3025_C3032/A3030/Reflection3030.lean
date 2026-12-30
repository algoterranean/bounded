import IOUS3022
namespace A3030
open A3006 A3014 A3022
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinarySourceTerms1071
open ATG.PaperII.BinarySourceInduction1071
open ATG.PaperII.IOUSNative2421 ATG.PaperII.IOUSStrictCook2421 ATG.PaperII.FullBoundedTransfer2446
open ATG.PaperII.PCMIndexedHull ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1500000

/-- Standard true totality of each strict P-verifiable task descends
    to the actual carrier, using the same represented input environment. -/
def TFNPTheory (M:Structure):Prop :=
  ∀ {n:Nat}(t:Term n)(p:OpenFormula (n+1)),
    (∀ x:Args n, ∃ w:Nat,w≤evalTerm t x ∧ standardEval (push w x) p) →
    ∀ x:Env M n,Holds M x (bEmbed (.someLE t (.openF p)))

theorem strict_tfnp (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    (hs:StrictAgreement U g C):TFNPTheory (model U g C):=by
  intro n t p hp x
  let r:=fun j=>bchoose (x j)
  have hr:∀ j,BRep U g (r j):=fun j=>bchoose_rep (x j)
  have hx:benv U g C r hr=x:=funext (fun j=>bchoose_eq (x j))
  rw [←hx]
  apply (hs t p r hr).mpr
  apply U.mono _ U.whole
  intro a _
  obtain ⟨w,hw,hv⟩:=hp (fun j=>r j a)
  apply (some_sem standardStructure _ t (.openF p)).mpr
  exact ⟨w,by rw [standard_value];exact hw,(standard_open p _).mpr hv⟩

/-- Exact Boolean combinations of strict existential atoms, not full BForm. -/
inductive BH (n:Nat):Type
  | atom : Term n → OpenFormula (n+1) → BH n
  | not : BH n → BH n
  | and : BH n → BH n → BH n
  | or : BH n → BH n → BH n
  | imp : BH n → BH n → BH n

def bhEmbed {n:Nat}:BH n→Form n
  | .atom t p=>bEmbed (.someLE t (.openF p))
  | .not p=>.not (bhEmbed p)
  | .and p q=>.and (bhEmbed p) (bhEmbed q)
  | .or p q=>.or (bhEmbed p) (bhEmbed q)
  | .imp p q=>.imp (bhEmbed p) (bhEmbed q)

theorem bh_coord (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    (hs:StrictAgreement U g C) {n:Nat}(p:BH n):Coord U g C (bhEmbed p):=by
  induction p with
  | atom t p=>exact hs t p
  | not p hp=>
    intro r hr
    simp only [bhEmbed,Holds,hp r hr,ATG.PaperII.BoundedSearchTransfer.complement_iff]
  | and p q hp hq=>
    intro r hr
    simp only [bhEmbed,Holds,hp r hr,hq r hr]
    exact ⟨fun h=>U.inter h.1 h.2,fun h=>⟨U.mono (fun _ x=>x.1) h,U.mono (fun _ x=>x.2) h⟩⟩
  | or p q hp hq=>
    intro r hr
    simp only [bhEmbed,Holds,hp r hr,hq r hr]
    exact ⟨fun h=>h.elim (fun a=>U.mono (fun _ x=>Or.inl x) a) (fun b=>U.mono (fun _ x=>Or.inr x) b),U.split⟩
  | imp p q hp hq=>
    intro r hr
    simp only [bhEmbed,Holds,hp r hr,hq r hr]
    exact large_imp U _ _

def BHTheory (M:Structure):Prop :=
  ∀ {n:Nat}(p:BH n),(∀ x:Args n,Holds standardStructure x (bhEmbed p))→
    ∀ x:Env M n,Holds M x (bhEmbed p)

theorem strict_bh (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    (hs:StrictAgreement U g C):BHTheory (model U g C):=by
  intro n p hp x
  let r:=fun j=>bchoose (x j)
  have hr:∀ j,BRep U g (r j):=fun j=>bchoose_rep (x j)
  have hx:benv U g C r hr=x:=funext (fun j=>bchoose_eq (x j))
  rw [←hx]
  exact (bh_coord U g C hs p r hr).mpr (U.mono (fun _ _=>hp _) U.whole)

/-- A packed graph certificate names an actual fixed total numerical
    function. The certificate need not be unique; only its projected
    output is fixed. Bounds, test, and projection are historical terms. -/
structure SVGraph {n:Nat}(f:Args n→Nat) where
  bound:Term n
  test:OpenFormula (n+1)
  project:Term (n+1)
  complete:∀ x:Args n,∃ w:Nat,w≤evalTerm bound x ∧ standardEval (push w x) test
  correct:∀ (x:Args n)(w:Nat),w≤evalTerm bound x→standardEval (push w x) test→
    evalTerm project (push w x)=f x

theorem sv_graph_closed (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    (hs:StrictAgreement U g C) {n:Nat}(f:Args n→Nat)(G:SVGraph f)
    (r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):
    BRep U g (fun a=>f (fun j=>r j a)):=by
  have h:=strict_tfnp U g C hs G.bound G.test G.complete (benv U g C r hr)
  obtain ⟨W,hW,hTest⟩:=(some_sem (model U g C) _ _ _).mp h
  let w:=bchoose W
  have hw:=bchoose_rep W
  rw [←bchoose_eq W] at hW hTest
  rw [←rpush_env] at hTest
  have hwb:=(full_bound_coord U g C G.bound r hr w hw).mp hW
  have hwt:=(open_coord_std U g C G.test _ _).mp hTest
  let y:=fun a=>evalTerm G.project (fun j=>rpush w r j a)
  have hy:BRep U g y:=term_rep U g C G.project (rpush w r) (rpush_rep U g w r hw hr)
  apply typed_saturate U g hy
  apply U.mono _ (U.inter hwb hwt)
  intro a ha
  have ht:standardEval (push (w a) (fun j=>r j a)) G.test:=
    (standard_open G.test _).mp (by simpa only [rpush_at] using ha.2)
  have he:=G.correct (fun j=>r j a) (w a) ha.1 ht
  change canonBits (f (fun j=>r j a))=canonBits (y a)
  rw [show y a=evalTerm G.project (push (w a) (fun j=>r j a)) by simp only [y,rpush_at];rfl]
  rw [he]

/-- Stronger source theorem than PCM: one historical IO-US source
    simultaneously satisfies all strict TFNP totals, every true
    universal Boolean combination, and the original native Q. No hPH. -/
theorem ious_positive_TFNP (io:IOUS V FP H)(cook:ConcreteStrictCook)(hQ:Cobham qNumerical):
    ∃ (P:IndexedProblem)(cl:CNClosed P.U P.g)(hg:Covers P.g)(Q:Code 5),
      (∀ x,evalCode Q x=qNumerical x) ∧
      StrictAgreement P.U P.g (actualClosed P.U P.g cl) ∧
      FullOpen (model P.U P.g (actualClosed P.U P.g cl)) ∧
      BareSharp (model P.U P.g (actualClosed P.U P.g cl)) ∧
      TFNPTheory (model P.U P.g (actualClosed P.U P.g cl)) ∧
      BHTheory (model P.U P.g (actualClosed P.U P.g cl)) ∧
      ModelD P.U P.g hg (actualClosed P.U P.g cl) Q:=by
  obtain ⟨P,cl,hg,ht,_,hAmb⟩:=actual_ious_model_ambient io
  let C:=actualClosed P.U P.g cl
  have hs:StrictAgreement P.U P.g C:=by
    intro n t p
    exact strict_coord_of_cook P.U P.g C hAmb t p (cook P.U P.g cl hg t p)
  obtain ⟨Q,hQ,h⟩:=cobham_Q_model P.U P.g hg C hQ
  have hp:PackedTotal P.U P.g:=(packed_signed_iff P.U P.g hg).mpr ((signed_typed_iff P.U P.g).mpr ht)
  have ho:=actual_source_full P.U P.g cl
  exact ⟨P,cl,hg,Q,hQ,hs,ho.1,ho.2,strict_tfnp P.U P.g C hs,strict_bh P.U P.g C hs,h.mp hp⟩

#print axioms strict_tfnp
#print axioms bh_coord
#print axioms strict_bh
#print axioms sv_graph_closed
#print axioms ious_positive_TFNP
end
end A3030
