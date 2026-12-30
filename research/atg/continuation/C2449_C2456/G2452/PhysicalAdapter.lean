import QueryPhysical
import PhysicalParser2455
import StrictAssembly
namespace G2452
open ATG.PhysicalRun2455 ATG.PhysicalVerifier2455
open ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.PaperII
open G2444 G2436 PNP.TM PNP.Strings PNP.Complexity
noncomputable section

/-- The explicit physical acceptance-preserving query plus actual verifier
machine suffices to instantiate the earlier G2444 formed maps. No
representability premise enters here. -/
def physicalCook_assemble {n k} (W : Term (n+1)) (q : Term (n+2))
 (tm : TM k) (width time : Polynomial) (query : Term (n+1))
 (hwidth : ∀ x w,evalTerm q (push w x)=1→w.size≤width.eval (rawTuple x).length)
 (ha : ∀ x s, let raw:=encodeSD (rawTuple x) s
    (steps tm (initConfig tm raw) (time.eval raw.length)).state=.halted .accept ↔
      evalTerm q (push (decodeBits s) x)=1)
 (hquery : ∀ x,(evalTerm query x).bits=encodeCNF
     (physicalCNF tm time (rawTuple x) (width.eval (rawTuple x).length)))
 (hproject : ∀ (x : Args (n+1)) (z : Nat),
    RawParser.verify (encodeCNF (physicalCNF tm time (rawTuple x) (width.eval (rawTuple x).length))) z.bits=true →
    let s:=(z.bits.drop 1).take (width.eval (rawTuple x).length)
    let raw:=encodeSD (rawTuple x) s
    (steps tm (initConfig tm raw) (time.eval raw.length)).state=.halted .accept) :
 PhysicalCook q where
 k := k
 tm := tm
 width := width
 time := time
 query := query
 width_paid := hwidth
 lifts := by
   intro x w hw
   rw [hquery]
   apply physical_lift tm width time x w (hwidth x w hw)
   apply (ha x (paddedBits (width.eval (rawTuple x).length) w)).mpr
   rw [paddedBits_decode]
   exact hw
 projects := by
   intro x z hz
   rw [hquery] at hz
   exact (ha x ((z.bits.drop 1).take (width.eval (rawTuple x).length))).mp (hproject x z hz)

#print axioms physicalCook_assemble
end
end G2452
