import FamilyTimeout3313
namespace ATG.PAResearch.L3313
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3293
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open Arithmetic (feval)
set_option maxHeartbeats 3000000
attribute [local irreducible] familyTimeoutD3313 normOf2797 normContrMatrix3313
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "contr" => ATG.PAResearch.L2693.contradictionFormula

-- Exact missing compiler obligations; a checked syntactic proof
-- certificate, not truth of its claimed contradiction. On a witness
-- its fast branch must actually yield a timely native terminal.
def FamilyFast3313(G:DFormula)(e:A.α):Prop :=
  ∀w,feval A (Arithmetic.push w (fun _=>A.zero)) normContrMatrix3313→
    ∃K d,∀N F,leP A K N→feval A (familyEnv3313 A F N) G→
      NumericTerminal A P true e F d∨NumericTerminal A P false e F d

-- On normalized consistency, actual full exhaustive branch yields a
-- late signed FIRST record at some family input for each degree.
def FamilySlow3313(G:DFormula)(e:A.α):Prop :=
  feval A (fun _=>A.zero) normCon2797→
    ∀d,leP A (oneA A) d→
    ∃N F q b n t Z T s,feval A (familyEnv3313 A F N) G∧
      Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord s)∧
      PowGraph A P (A.add n (twoA A)) d T∧ltP A T t

include P in
theorem familyConCalibration3313(G:DFormula)(e:A.α)
    (hv:NumericValid A P e)
    (hgen:∀N,∃F,feval A (familyEnv3313 A F N) G∧F≠A.zero)
    (huniq:∀N F F',feval A (familyEnv3313 A F N) G→feval A (familyEnv3313 A F' N) G→F=F')
    (htotal:Total3293 A P e)
    (hfast:FamilyFast3313 A P G e)(hslow:FamilySlow3313 A P G e):
    feval A (fun _=>e) (familyTimeoutD3313 G)↔feval A (fun _=>A.zero) normCon2797:=by
  classical
  have hn:∀N F,feval A (familyEnv3313 A F N) G→F≠A.zero:=by
    intro N F hf
    obtain ⟨F',hf',hn'⟩:=hgen N
    exact (huniq N F F' hf hf').symm ▸ hn'
  rw [familyTimeoutExact3313 A P G e hv hn]
  constructor
  · intro ht
    unfold normCon2797
    change ¬feval A (fun _=>A.zero) (normOf2797 contr)
    intro hp
    rw [normContrLiteral3313] at hp
    change (∃w,feval A (Arithmetic.push w (fun _=>A.zero)) normContrMatrix3313) at hp
    obtain ⟨w,hw⟩:=hp
    obtain ⟨K,d,hD⟩:=hfast w hw
    obtain ⟨D,hDpos,hAll⟩:=familyEventuallyClock3313 A P G e K d hgen huniq htotal hD
    obtain ⟨N,F,hG,hTimeout⟩:=ht D hDpos
    have hno:∀v,¬NumericTerminal A P v e F D:=timeoutImplies3277 A P e F D hTimeout
    rcases hAll N F hG with hYes|hNo
    · exact hno true hYes
    · exact hno false hNo
  · intro hcon d hd
    obtain ⟨N,F,q,b,n,t,Z,T,s,hG,hr,hpow,hlate⟩:=hslow hcon d hd
    exact ⟨N,F,hG,lateRecordTimeout3313 A P e F d q b n t Z T s hv (hn N F hG) hr hpow hlate⟩
#print axioms familyConCalibration3313
end ATG.PAResearch.L3313
