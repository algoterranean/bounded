import Frame2982
import Bridge2966
import PaperIICanonicalRecords
namespace A2990
open A2966 A2982 A2958 PNP.TM PaperI.Native
open ATG.PaperII (Word)
open ATG.PaperII.CanonicalRecords ATG.PaperII.Loader
open PNP.Complexity

def firstWithin {n:Nat}(M:TM n)(c:PNP.TM.Config n):Nat→Option Nat
| 0=>if c.state.isHalted then some 0 else none
| B+1=>if c.state.isHalted then some 0 else (firstWithin M (PNP.TM.step M c) B).map (·+1)

theorem firstWithin_exact {n:Nat}(M:TM n)(c:PNP.TM.Config n)(t B:Nat)(yes:Bool)
    (h:firstSigned M c yes t)(ht:t≤B):firstWithin M c B=some t:=by
  induction B generalizing c t with
  | zero=>
    have he:t=0:=by omega
    subst t
    have hh:=h.2
    cases y:yes <;> cases s:c.state <;> simp_all [firstWithin,MachineState.isAccept,MachineState.isReject,MachineState.isHalted]
  | succ B ih=>
    cases t with
    | zero=>
      have hh:=h.2
      cases y:yes <;> cases s:c.state <;> simp_all [firstWithin,MachineState.isAccept,MachineState.isReject,MachineState.isHalted]
    | succ t=>
      obtain ⟨hl,hf⟩:=(firstSigned_succ M c yes t).mp h
      rw [firstWithin,hl]
      simp [ih _ _ hf (by omega)]

def buildOrdinary {n:Nat}(M:TM n)(F assignment:Word)(B d:Nat)(yes:Bool):OrdinaryCert :=
  let t:=(firstWithin M (initConfig M F) B).getD 0
  ⟨t,d,yes,traceRows M (initConfig M F) t,clockWord (F.length+2) t d,assignment⟩

theorem buildOrdinary_exact {n:Nat}(M:TM n)(F challenge assignment:Word)(B k d:Nat)(yes:Bool)
    (h:(steps M (initConfig M F) k).state=.halted (if yes then .accept else .reject))
    (hk:k≤B)(hd:0<d)(hcap:k≤(F.length+2)^d)
    (hv:(if yes then ATG.PaperII.RawParser.verify (mark F) assignment else !ATG.PaperII.RawParser.verify (mark F) challenge)=true):
    let cert:=buildOrdinary M F assignment B d yes
    0<cert.elapsed ∧ cert.elapsed≤k ∧ cert.degree=d ∧ cert.yes=yes ∧
      checkWordQ (serialize M) (mark F) (degreeWord d) challenge (certWord cert)=true:=by
  obtain ⟨t,ht,htk,hs⟩:=actual_first_exists M F k yes h
  have hf:=firstWithin_exact M _ t B yes hs (by omega)
  have hclock:=clockWord_valid (F.length+2) t d (by omega) (by omega) (htk.trans hcap)
  dsimp [buildOrdinary]
  rw [hf]
  simp only [Option.getD_some,check_word_roundtrip]
  refine ⟨ht,htk,trivial,trivial,?_⟩
  exact (checkOrdinaryQ_exact M F challenge _).mpr ⟨ht,hd,rfl,hs,hclock,hv⟩

#print axioms firstWithin_exact
#print axioms buildOrdinary_exact
end A2990
