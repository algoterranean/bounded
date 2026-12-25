import PaperIMFVNamedValid
import GuardedSubpowerWholeTheory

/-! Genuine MFV terminal countermodel using the existing actual finite
unlike-prime lower bound and the SAME square seed appointment machinery.
The chosen family is literally the full named MFV heap words, not a
SAT compiler or another formalization of positivity. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.GuardedAdviceSeedModel ATG.GuardedAdviceAppointment ATG.GuardedSquareSeed
open ATG.GuardedSubpowerDiagonal ATG.GuardedAdviceModClosure
open ATGPaperIIITrace PaperI.Native PaperI.NativeFormula PaperI.TerminalAmbient PaperI.AppointmentFair
open PaperI.SubpowerAvoidance PaperI.AdviceGrant PaperI.AdviceTheory PaperI.ActualDecisionSyntax
noncomputable section
set_option maxHeartbeats 2000000

def standardMFVFamily {q : Nat} (x : SGen q) (t : Nat) : Bits :=
  heapWord (mfvHost q (trim x.val.2) t (bitlen (t-1)) (bitlen ((t+1)*q)))

def namedMFVFamily (G : AdviceSeed) (q : Nat) (j : (hull G).Num) : (hull G).Str :=
  namedStr G (sourceFor G q j)

theorem namedMFV_coordinates (p q : Nat) (hq:q=2∨q=3) (H : Nat→Nat)
    (x : Nat→SGen q) (ts : Nat→List Nat) (j : (hull (sqSeed p H x ts)).Num) :
    (emb (sqSeed p H x ts)).str (namedMFVFamily (sqSeed p H x ts) q j)=
      ofStrings (fun i=>standardMFVFamily (x i) (nr (sqSeed p H x ts) (nName (sqSeed p H x ts) j) i)) := by
  let G:=sqSeed p H x ts
  change ofStrings (fun i=>sr G (sourceFor G q j) i)=_
  congr 1
  funext i
  unfold sourceFor standardMFVFamily
  exact namedSourceProg_run G q hq (nName G j) .input i

theorem actual_mfv_terminal_nonexistence (p q : Nat) (hq:q=2∨q=3) (H : Nat→Nat)
    (x : Nat→SGen q) (ts : Nat→List Nat) (hx : ∀ i,i≤budget (x i))
    (hfail : ∀ j,∀ᶠ i in (U : Filter Nat),sqAvoid p H j (x i) (fun m=>(ts i).getD m 0))
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (sqEval p H j (x i) ((ts i).take (support (codeAt j)))) (standardMFVFamily (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0)) :
    let G:=sqSeed p H x ts
    (∀ n s,¬Holds (hull G) n s MFVUDec) ∧ (∀ n s,¬Holds (hull G) n s MFVTDec) := by
  let G:=sqSeed p H x ts
  have hU : ∀ n s,¬Holds (hull G) n s MFVUDec := by
    intro n s h
    obtain ⟨E,hE⟩:=MFVUDec_verdict _ n s h
    apply sq_terminal_refutation p H (by omega:0<q) x ts standardMFVFamily hx hfail hsel
      (namedMFVFamily G q) (namedMFV_coordinates p q hq H x ts)
    refine ⟨E,fun j hj=>?_⟩
    obtain ⟨v,hv,hc⟩:=hE _ (actual_named_mfv_valid G q hq j)
    exact ⟨v,hv,hc.trans (actual_named_mfv_iff_prefix G q hq j)⟩
  exact ⟨hU,fun n s h=>hU n s (MFVTDec_implies_UDec _ n s h)⟩

theorem actual_mfv_subpower_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (hq:q=2∨q=3) :
    ∃ G : AdviceSeed,G.m=p∧Satisfies (hull G) (theory p subpowerGuards)∧
      (∀ n s,¬Holds (hull G) n s MFVUDec)∧(∀ n s,¬Holds (hull G) n s MFVTDec) := by
  let H:=diagonalCap guardSample
  have hH:SubpowerCap H := diagonalCap_subpower guardSample guardSample_subpower
  obtain ⟨x,ts,hx,_,ha,hfail,hsel⟩:=sq_genuine_seed p q H (actual_square_finite p q hpq H hH) standardMFVFamily
  let G:=sqSeed p H x ts
  have hgrowth:=sq_growth p H x ts hx ha
  have hm:0<G.m := (Fact.out : Nat.Prime p).pos
  have hcap : ∀ g,subpowerGuards g→CapAdequate G g := by
    intro g hg
    exact adequate_of_envelope G hgrowth g (chosenEnvelope g) (chosenEnvelope_correct g hg) (sq_cap_chosen p x ts hx g)
  obtain ⟨hU,hT⟩:=actual_mfv_terminal_nonexistence p q hq H x ts hx hfail hsel
  exact ⟨G,rfl,hull_satisfies_theory G hm subpowerGuards hcap,hU,hT⟩

theorem actual_mfv_subpower_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (hq:q=2∨q=3) :
    ¬Provable (theory p subpowerGuards) MFVUDec∧¬Provable (theory p subpowerGuards) MFVTDec := by
  obtain ⟨G,_,hT,hU,hnoT⟩:=actual_mfv_subpower_countermodel p q hpq hq
  let n:NEnv (hull G):=fun _=>(hull G).zero
  let s:SEnv (hull G):=fun _=>defaultStr G
  exact ⟨countermodel_nonproof _ hT n s (hU n s),countermodel_nonproof _ hT n s (hnoT n s)⟩

theorem actual_mfv_every_prime_nonproof (p : Nat) [Fact p.Prime] :
    ¬Provable (theory p subpowerGuards) MFVUDec∧¬Provable (theory p subpowerGuards) MFVTDec := by
  by_cases hp:p=2
  · letI:Fact (Nat.Prime 3):=⟨by decide⟩
    exact actual_mfv_subpower_nonproof p 3 (by omega) (Or.inr rfl)
  · letI:Fact (Nat.Prime 2):=⟨by decide⟩
    exact actual_mfv_subpower_nonproof p 2 hp (Or.inl rfl)

#print axioms namedMFV_coordinates
#print axioms actual_mfv_terminal_nonexistence
#print axioms actual_mfv_subpower_countermodel
#print axioms actual_mfv_subpower_nonproof
#print axioms actual_mfv_every_prime_nonproof
end
end PaperI.MFV
