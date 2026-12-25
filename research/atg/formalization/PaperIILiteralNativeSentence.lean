import PaperIILiteralCoordNonproof
/-! Literal CN totality sentence with precisely identified formed native
checker symbols. Standard formation/exactness of those symbols is an
explicit remaining compiler obligation; no arbitrary predicate symbol
is inserted in the textbook language. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace ATG.PaperII.LiteralNativeSentence
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.TypedNativeTotal ATG.PaperII.LiteralFormulaCoord
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.GrammarVPVLanguage
open ATG.GrammarVPVFormedPower ATG.GrammarVPVTextbookTheory
open ATG.GrammarVPVTextbookLK2
noncomputable section

abbrev C0 := EmptyCtx
abbrev C1 := PushCtx Ty.str C0
abbrev C2 := PushCtx Ty.num C1
abbrev C3 := PushCtx Ty.str C2
abbrev C4 := PushCtx Ty.num C3
abbrev C5 := PushCtx Ty.str C4
abbrev C6 := PushCtx Ty.str C5
abbrev C7 := PushCtx Ty.str C6

structure NativeNames where
  validCode : Code 1 (fun _=>Ty.str) Ty.num
  verifierCode : Code 2 (fun _=>Ty.str) Ty.num
  terminalCode : Bool→Code 6 C6 Ty.num
  valid_exact : ∀ x, (realizeCode validCode).run x=1 ↔ valid (x 0)
  verifier_exact : ∀ x,(realizeCode verifierCode).run x=1 ↔ markedVerify (x 0) (x 1)
  terminal_exact : ∀ b x,(realizeCode (terminalCode b)).run x=1 ↔
    typedVerdict (x 5) (x 4) (x 3) (x 2) (x 1) (x 0) b

def validAtom (N : NativeNames) : CNFormula C2 :=
  .equal (.app N.validCode (fun _=>.var 1)) oT
def positiveAtom : CNFormula C2 := .neg (.equal (.var 0) zT)
def markedAtom : CNFormula C3 := .neg (.equal (.app .len (fun _=>.var 0)) zT)
def verifyAtom (N : NativeNames) : CNFormula C7 :=
  .equal (.app N.verifierCode ![.var 4,.var 0]) oT
def satAtom (N : NativeNames) : CNFormula C6 := .ex .str (verifyAtom N)
def terminalAtom (N : NativeNames) (b : Bool) : CNFormula C6 :=
  .equal (.app (N.terminalCode b) (fun j=>.var j)) oT
def verdictBody (N : NativeNames) : CNFormula C6 :=
  .or (.and (terminalAtom N true) (satAtom N))
    (.and (terminalAtom N false) (.neg (satAtom N)))
def queryBody (N : NativeNames) : CNFormula C3 :=
  .or (.neg markedAtom) (.ex .num (.ex .str (.ex .str (verdictBody N))))
def literalTotal (N : NativeNames) : CNFormula C0 :=
  .ex .str (.ex .num (.and (validAtom N) (.and positiveAtom (.all .str (queryBody N)))))

theorem valid_coord (N : NativeNames) (U : Large PaperI.Native.Bits) (g : Nat→Routine)
    (r : REnv U g C2) :
    Coord U g (validAtom N) r ↔ U.mem (fun x=>valid ((r 1).1 x)) := by
  change U.mem (fun x=>(realizeCode N.validCode).run (fun _=>(r 1).1 x)=1) ↔ _
  simp_rw [N.valid_exact]

theorem positive_coord (U : Large PaperI.Native.Bits) (g : Nat→Routine) (r : REnv U g C2) :
    Coord U g positiveAtom r ↔ U.mem (fun x=>0<(show Nat from (r 0).1 x)) := by
  change ¬U.mem (fun x=>(show Nat from (r 0).1 x)=0) ↔ _
  rw [←ATG.PaperII.BoundedSearchTransfer.complement_iff]
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx <;> omega

theorem marked_coord (U : Large PaperI.Native.Bits) (g : Nat→Routine) (r : REnv U g C3) :
    Coord U g markedAtom r ↔ U.mem (fun x=>marked ((r 0).1 x)) := by
  change ¬U.mem (fun x=>((r 0).1 x).val.length=0) ↔ _
  rw [←ATG.PaperII.BoundedSearchTransfer.complement_iff]
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx <;>
    simpa [marked] using hx

theorem terminal_coord (N : NativeNames) (U : Large PaperI.Native.Bits) (g : Nat→Routine)
    (r : REnv U g C6) (b : Bool) :
    Coord U g (terminalAtom N b) r ↔
      U.mem (fun x=>typedVerdict ((r 5).1 x) ((r 4).1 x) ((r 3).1 x)
        ((r 2).1 x) ((r 1).1 x) ((r 0).1 x) b) := by
  change U.mem (fun x=>(realizeCode (N.terminalCode b)).run (fun j=>(r j).1 x)=1) ↔ _
  simp_rw [N.terminal_exact]

theorem verify_coord (N : NativeNames) (U : Large PaperI.Native.Bits) (g : Nat→Routine)
    (r : REnv U g C7) :
    Coord U g (verifyAtom N) r ↔ U.mem (fun x=>markedVerify ((r 4).1 x) ((r 0).1 x)) := by
  simp only [verifyAtom,Coord,realizeMatrix,satisfies,realizeTerm,eval,oT,realizeCode,ATG.GrammarVPVSchemes.bconst]
  simp_rw [N.verifier_exact]
  rfl

theorem sat_coord (N : NativeNames) (U : Large PaperI.Native.Bits) (g : Nat→Routine)
    (r : REnv U g C6) : Coord U g (satAtom N) r ↔ TypedSAT U g (r 3).1 := by
  change (∃ a : TRep U g .str,Coord U g (verifyAtom N) (rpush .str a r)) ↔ _
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a.1,a.2,(verify_coord N U g _).mp ha⟩
  · rintro ⟨a,ha,hv⟩
    exact ⟨⟨a,ha⟩,(verify_coord N U g _).mpr hv⟩

theorem coord_total_of_typed (N : NativeNames) (U : Large PaperI.Native.Bits) (g : Nat→Routine)
    (h:TypedTotal U g) : Coord U g (literalTotal N) (fun j=>Fin.elim0 j) := by
  obtain ⟨E,d,hE,hd,hvalid,hpos,h⟩:=h
  let e : TRep U g .str:=⟨E,hE⟩
  let n : TRep U g .num:=⟨d,hd⟩
  let r2 : REnv U g C2:=rpush .num n (rpush .str e (fun j=>Fin.elim0 j))
  refine ⟨e,n,(valid_coord N U g r2).mpr hvalid,(positive_coord U g r2).mpr hpos,?_⟩
  intro F
  let r3 : REnv U g C3:=rpush .str F r2
  by_cases hm:U.mem (fun x=>marked (F.1 x))
  · right
    obtain ⟨t,z,w,b,ht,hz,hw,hv,hb⟩:=h F.1 F.2 hm
    let a : TRep U g .num:=⟨t,ht⟩
    let c : TRep U g .str:=⟨z,hz⟩
    let l : TRep U g .str:=⟨w,hw⟩
    let r6 : REnv U g C6:=rpush .str l (rpush .str c (rpush .num a r3))
    refine ⟨a,c,l,?_⟩
    cases b
    · exact Or.inr ⟨(terminal_coord N U g r6 false).mpr hv,fun hs=>by
        have hh:=hb.mpr ((sat_coord N U g r6).mp hs); contradiction⟩
    · exact Or.inl ⟨(terminal_coord N U g r6 true).mpr hv,
        (sat_coord N U g r6).mpr (hb.mp rfl)⟩
  · exact Or.inl (fun hmark=>hm ((marked_coord U g r3).mp hmark))

/-- Actual exact printed LK2 nonproof, conditional only on the specified
source model, formed CN closure, marker closure, and actual formed names
for the three native predicate families. -/
theorem literal_native_nonproof (N : NativeNames) (P : Problem)
    (cc : CanonicalClosure P) (mc : MarkerClosed P.U P.g) (cl : CNClosed P.U P.g) :
    ¬Provable LiteralVPV (.neg (literalTotal N)) := by
  exact ATG.PaperII.LiteralCoordNonproof.literal_nonproof_of_coord P.U P.g cl (literalTotal N)
    (coord_total_of_typed N P.U P.g (typed_source_total P cc mc))

#print axioms valid_coord
#print axioms positive_coord
#print axioms marked_coord
#print axioms terminal_coord
#print axioms verify_coord
#print axioms sat_coord
#print axioms coord_total_of_typed
#print axioms literal_native_nonproof
end
end ATG.PaperII.LiteralNativeSentence
