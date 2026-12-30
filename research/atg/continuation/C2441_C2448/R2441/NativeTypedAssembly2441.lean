import NativePhysicalStatic2441
import NativePhysicalTerminal2441
import NativeSourceTruth2433
import ArchivedWeakFamily2441

/-! Native old total assembly with a single concrete remaining rank-name
production interface (and actual typed physical totality). This separates
the smaller actual model proof from the large physical name producer. -/
namespace PaperI.Seven.NativeTypedAssembly2441
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.SourceOrdinaryBasic1070 ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.SourceV0Comprehension1070 ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.TypedNativeTotal ATG.GrammarVPVSorted
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.ActualDecisionSyntax
open PaperI.ClockedTerminal PaperI.OrdinaryVerifier
open PaperI.Seven.NativePhysicalStatic2441 PaperI.Seven.NativePhysicalTerminal2441
open PaperI.Seven.NativeSourceTruth2433 PaperI.Seven.NativeBUnion2433 PaperI.Seven.NativeWeakStages2433
open PaperI.Seven.ArchivedWeakFamily2441
noncomputable section
set_option maxHeartbeats 1400000

abbrev Bits := PaperI.Native.Bits

/-- Exactly the physical q, width, and rank-prefix names for each
represented valid code. No target-model predicate is assumed. -/
def RankNames (U : Large Bits) (g : Nat → Routine) : Prop :=
  ∀ E : TRep U g .str,
    ∃ q b : TRep U g .num, ∃ R : TRep U g .str,
      ∀ x C, parseMarked .decision (E.1 x).val=some C →
        q.1 x=C.q ∧ b.1 x=width C.q ∧
          rankPrefix C.q (width C.q) (R.1 x).val=some (rankRows C.q)

theorem valid_from_names (U : Large Bits)(g : Nat→Routine)(cl : CNClosed U g)
    (hn : RankNames U g) (E : TRep U g .str)
    (hV : U.mem (fun x=>valid (E.1 x))) :
    ValidDecCodeI (oldModel U g cl) (qrep E.1 E.2) := by
  obtain ⟨q,b,R,h⟩ := hn E
  apply old_valid_of_physical U g cl q b E R
  apply U.mono _ hV
  intro x hx
  obtain ⟨C,hC⟩ := hx
  obtain ⟨hq,hb,hR⟩ := h x C hC
  change Eval listModel (bodyEnv (q.1 x) (b.1 x)) _ _
  rw [hq,hb]
  exact (staticFormula_exact .decision _ _ _ _).mpr ⟨C,rankRows C.q,hC,rfl,hR,rankRows_ok C.q⟩

theorem terminal_from_names (U : Large Bits)(g : Nat→Routine)(cl : CNClosed U g)
    (hg : Covers g)(hn : RankNames U g)
    (H : Satisfies (oldModel U g cl) V0.Axiom)
    (E F : TRep U g .str)(d t : TRep U g .num)(Z W : TRep U g .str)(v : Bool)
    (hV : U.mem (fun x=>typedVerdict (E.1 x) (d.1 x) (F.1 x) (t.1 x) (Z.1 x) (W.1 x) v)) :
    ClockedTerminalI (oldModel U g cl) v (qrep E.1 E.2) (qrep F.1 F.2) (qrep d.1 d.2) := by
  obtain ⟨q,b,R,h⟩ := hn E
  let n := nRep U g hg F
  apply terminal_of_physical_coords U g cl H E F Z W q b n t d v
  apply U.mono _ hV
  intro x hx
  obtain ⟨hm,C,hC,hv⟩:=hx
  obtain ⟨hq,hb,_⟩:=h x C hC
  have hF:(F.1 x).val=mark (rawOf (F.1 x)):=(congrArg Subtype.val (marked_raw _ hm)).symm
  exact (FormedTerminalNames.clocked_supplied_exact _ _ _ _ _ _ _ _ _ _).mpr
    ⟨C,rawOf (F.1 x),hC,hq,hb,hF,rfl,hv⟩

theorem typed_ordinary_from_names (U : Large Bits)(g : Nat→Routine)(cl : CNClosed U g)
    (hg:Covers g)(names : RankNames U g)(h:TypedTotal U g) :
    OrdinaryTDecI (oldModel U g cl) := by
  let H:=old_satisfies_V0 U g cl
  obtain ⟨E,d,hE,hd,hV,hpos,hquery⟩:=h
  let e:TRep U g .str:=⟨E,hE⟩
  let k:TRep U g .num:=⟨d,hd⟩
  refine ⟨qrep E hE,qrep d hd,(old_positive_coord U g cl k).mpr hpos,
    valid_from_names U g cl names e hV,?_⟩
  intro V hV
  let F:=chooseRep V
  rw [←chooseRep_eq V] at hV ⊢
  have hm:U.mem (fun x=>marked (F.1 x)):=(old_marked_coord U g cl H F).mp hV
  obtain ⟨t,Z,W,b,ht,hZ,hW,hv,hb⟩:=hquery F.1 F.2 hm
  have hc:=terminal_from_names U g cl hg names H e F k ⟨t,ht⟩ ⟨Z,hZ⟩ ⟨W,hW⟩ b hv
  have hs:=old_sat_coord U g cl F
  cases b
  · exact Or.inr ⟨hc,fun H=>Bool.false_ne_true (hb.mpr (hs.mp H))⟩
  · exact Or.inl ⟨hc,hs.mpr (hb.mp rfl)⟩

theorem typed_literal_from_names (U : Large Bits)(g : Nat→Routine)(cl : CNClosed U g)
    (hg:Covers g)(names : RankNames U g)(h:TypedTotal U g)
    (n:NEnv (oldModel U g cl))(s:SEnv (oldModel U g cl)) :
    Holds (oldModel U g cl) n s OrdinaryTDecFormula :=
  (OrdinaryTDecFormula_sem _ (old_satisfies_V0 U g cl) n s).mpr
    (typed_ordinary_from_names U g cl hg names h)

/-- Both nonproof polarities over the literal archived weak hierarchy.
The actual positive model construction has been reduced to Covers,
represented rank-name production, and TypedTotal on a CNClosed hull;
the negative model is already independently constructed. -/
theorem covered_independence_from_typed (p : Nat) [Fact p.Prime]
    (U : Large Bits)(g : Nat→Routine)(cl : CNClosed U g)
    (hg:Covers g)(names : RankNames U g)(h:TypedTotal U g) :
    ArchivedAllNonproof p OrdinaryTDecFormula ∧
    ArchivedAllNonproof p (.not OrdinaryTDecFormula) := by
  refine ⟨archived_family_negative p,(archived_family_exact p _).mp ?_⟩
  let n : NEnv (oldModel U g cl) := fun _ => (oldModel U g cl).zero
  let s : SEnv (oldModel U g cl) := fun _ => defaultCar U g cl .str
  exact covered_nonproof_model p _ _ (old_source_B_union U g cl p (Fact.out : p.Prime).pos) n s
    (fun hneg=>hneg (typed_literal_from_names U g cl hg names h n s))

#print axioms valid_from_names
#print axioms terminal_from_names
#print axioms typed_ordinary_from_names
#print axioms typed_literal_from_names
#print axioms covered_independence_from_typed
end
end PaperI.Seven.NativeTypedAssembly2441
