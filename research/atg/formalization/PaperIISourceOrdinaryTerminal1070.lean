import PaperIISourceOrdinaryValid1070
import PaperIISourceClockedCoord1070
import PaperIISourceOrdinaryBasic1070

/-! Literal old ordinary first-terminal plus capped-clock certificate
equivalence in the actual represented source reduct. Numeric fields
q,b,n are natively supplied; chronological Z and clock W are precisely
the same existing represented certificate words. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceOrdinaryTerminal1070
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.SourceOrdinaryValid1070 ATG.PaperII.SourceClockedCoord1070
open ATG.PaperII.SourceOrdinaryBasic1070
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.MarkedTypedBridge ATG.PaperII.TypedNativeTotal
open ATG.GrammarVPVSorted
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.ClockedTerminal PaperI.TerminalAmbient
open PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
abbrev Bits:=PaperI.Native.Bits

theorem clocked_record_internal (M:Model)(H:Satisfies M V0.Axiom)
    (E F Z W:M.Str)(q b n t d:M.Num)(v:Bool):
    ClockedRecord M E F q b n t d Z W v↔
      Eval M (terminalNums M q b n t) (terminalStrings M E F Z) (PaperI.TerminalFormula.firstRecord v) ∧
      d≠M.zero ∧ Eval M (clockNums M n t d) (fun _=>W) clockFormula:=by
  let S:SEnv M:=fun _=>E
  let BF:=basic_facts M H S
  have h2:nv M 2=M.add M.one M.one:=by
    change M.add (M.add M.zero M.one) M.one=_
    rw [zero_add BF H S]
  have hn:subNEnv M (nc q b n t d) (sc E Z F W) csN=clockNums M n t d:=by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;>
      simp [subNEnv,csN,nc,nTuple,clockNums,ATG.TwoSorted.evalTerm,h0,h1,h2]
  have hs:subSEnv M (sc E Z F W) csS=fun _=>W:=by
    funext i
    simp [subSEnv,csS,sc]
  unfold ClockedRecord clockedRecord
  simp only [Eval,prefix_scope,eval_subBound,hn,hs]
  rfl

def nRep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(F:TRep U g .str):TRep U g .num:=
  ⟨fun x=>(rawOf (F.1 x)).length,
    SourceUnaryClosure.length_rep U g hg _ ((marker_closed U g hg).stripRep _ F.2)⟩

theorem old_terminal_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g)
    (H:Satisfies (oldModel U g cl) V0.Axiom)
    (E F:TRep U g .str)(d:TRep U g .num)(hd:U.mem (fun x=>0<d.1 x))(v:Bool):
    ClockedTerminalI (oldModel U g cl) v (qrep E.1 E.2) (qrep F.1 F.2) (qrep d.1 d.2)↔
      ∃ t:TRep U g .num,∃ Z W:TRep U g .str,
        U.mem (fun x=>typedVerdict (E.1 x) (d.1 x) (F.1 x) (t.1 x) (Z.1 x) (W.1 x) v):=by
  let M:=oldModel U g cl
  let S:SEnv M:=fun _=>qrep E.1 E.2
  let BF:=basic_facts M H S
  have hd':M.le M.one (qrep d.1 d.2):=(old_positive_coord U g cl d).mpr hd
  have hnz:qrep d.1 d.2≠M.zero:=by
    intro h
    rw [h] at hd'
    have h1:=BF.B7 M.one M.zero hd' (BF.B9 M.one)
    have h0:=BF.B1 M.zero
    change M.add M.zero M.one≠M.zero at h0
    rw [zero_add BF H S] at h0
    exact h0 h1
  constructor
  · rintro ⟨t,q,b,n,Z,W,hT,hW⟩
    have hrec:ClockedRecord M (qrep E.1 E.2) (qrep F.1 F.2) q b n t (qrep d.1 d.2) Z W v:=
      (clocked_record_internal _ H _ _ _ _ _ _ _ _ _ _).mpr ⟨hT,hnz,hW⟩
    rw [←chooseRep_eq t,←chooseRep_eq q,←chooseRep_eq b,←chooseRep_eq n,←chooseRep_eq Z,←chooseRep_eq W] at hrec
    have hc:=(clocked_coord U g cl (chooseRep q) (chooseRep b) (chooseRep n)
      (chooseRep t) d E (chooseRep Z) F (chooseRep W) v).mp hrec
    refine ⟨chooseRep t,chooseRep Z,chooseRep W,?_⟩
    apply U.mono _ hc
    intro x hx
    obtain ⟨C,raw,hC,_,_,hF,_,hV⟩:=(FormedTerminalNames.clocked_supplied_exact _ _ _ _ _ _ _ _ _ _).mp hx
    have hm:marked (F.1 x):=by
      change (F.1 x).val≠[]
      rw [hF];simp [mark]
    have he:rawOf (F.1 x)=raw:=by simp [rawOf,hF,mark]
    exact ⟨hm,C,hC,he.symm ▸ hV⟩
  · rintro ⟨t,Z,W,hV⟩
    let q:=qRep U g hg E
    let b:=bRep U g hg E
    let n:=nRep U g hg F
    have hC:U.mem (fun x=>ClockedRecord listModel (E.1 x).val (F.1 x).val
        (q.1 x) (b.1 x) (n.1 x) (t.1 x) (d.1 x) (Z.1 x).val (W.1 x).val v):=by
      apply U.mono _ hV
      intro x hx
      obtain ⟨hm,C,hC,hv⟩:=hx
      obtain ⟨hq,hb,_⟩:=represented_rank_exact U g hg E x C hC
      have hF:(F.1 x).val=mark (rawOf (F.1 x)):=(congrArg Subtype.val (marked_raw _ hm)).symm
      exact (FormedTerminalNames.clocked_supplied_exact _ _ _ _ _ _ _ _ _ _).mpr
        ⟨C,rawOf (F.1 x),hC,hq,hb,hF,rfl,hv⟩
    have hrec:=(clocked_coord U g cl q b n t d E Z F W v).mpr hC
    obtain ⟨hT,_,hW⟩:=(clocked_record_internal _ H _ _ _ _ _ _ _ _ _ _).mp hrec
    exact ⟨qrep t.1 t.2,qrep q.1 q.2,qrep b.1 b.2,qrep n.1 n.2,qrep Z.1 Z.2,qrep W.1 W.2,hT,hW⟩

#print axioms clocked_record_internal
#print axioms old_terminal_coord
end
end ATG.PaperII.SourceOrdinaryTerminal1070
