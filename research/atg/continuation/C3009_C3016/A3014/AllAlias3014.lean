import Cobham3014
import PaperIIAliasSyntax2418
import PaperIIBinarySourceTerms1071
import PaperIIBinarySATFinal1071
namespace A3014
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction
open ATG.PaperII.RealizedOpen2418
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.BinaryCNCompiler1071
open ATG.PaperII.BinarySATFinal1071
noncomputable section
set_option maxHeartbeats 1000000
abbrev Bits := PaperI.Native.Bits

/-- Every standard Cobham function has a single chosen formed code.
Interpret all of these aliases in the already existing binary model. -/
def allCobham : AliasLanguage where
  Symbol n:={f:Args n→Nat // Cobham f}
  numerical f:=f.val
  representative f:=Classical.choose (cobham_code f.property)
  realized f:=Classical.choose_spec (cobham_code f.property)

theorem allCobham_closed (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    {n:Nat}(f:Args n→Nat)(hf:Cobham f)(r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):
    BRep U g (fun x=>f (fun j=>r j x)):=by
  obtain ⟨c,hc⟩:=cobham_code hf
  apply typed_saturate U g (C _ c r hr)
  apply U.mono _ U.whole
  intro x _
  change canonBits (f (fun j=>r j x))=canonBits (evalCode c (fun j=>r j x))
  rw [hc]

theorem alias_true_open (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)
    {n:Nat}(p:AOpen allCobham n)(hp:∀ x,aliasStandard allCobham x p):
    ∀ x:Env (model U g C) n,aliasHolds allCobham (model U g C) x p:=by
  intro x
  apply (translate_holds_open allCobham (model U g C) p x).mp
  apply universal_open
  intro y
  exact (translate_standard_open allCobham p y).mpr (hp y)

theorem cn_all_Cobham (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    {n:Nat}(f:Args n→Nat)(hf:Cobham f)(r:Fin n→Bits→Nat)(hr:∀ j,BRep U g (r j)):
    BRep U g (fun x=>f (fun j=>r j x)):=by
  apply allCobham_closed U g (closure_from_compile U g cl (fun _ c=>code_compile actual_mul actual_notation c)) f hf r hr

#print axioms allCobham_closed
#print axioms alias_true_open
#print axioms cn_all_Cobham
end
end A3014
