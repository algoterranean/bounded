import PaperIISourceGeneratorWire
import PaperIISourceVirtualPhysicalRun
/-! Whole first generator chronology: its genuine native emitted word
becomes exactly the shifted input data sector and synchronized origin
track. The fifth sector remains entirely blank. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceGeneratorWireWhole
open PaperI.Native ATG.PaperII.FairProducer
open ATG.PaperII.SourceVirtualInput
open ATG.PaperII.SourceGeneratorWire (lift lift_cfg init_wire wire_step)
open ATG.PaperII.SourceVirtualWhole (source_inv)
open ATG.PaperII.PCMSearchBuffer (srun)
open ATG.PaperII.PCMClockSplice (zeroTape read_good)
abbrev Bits := PaperI.Native.Bits
abbrev GenSpec := ATG.PaperII.SourceGeneratorWire.spec

def genRun (P:Search) (F:Bits) (L t:Nat) :=
  iterate (step .decision (some (ATG.PaperII.PCMDecisionFull.code (GenSpec P))) F)
    (initial .decision (some (ATG.PaperII.PCMDecisionFull.code (GenSpec P))) L) (t+1)

theorem gen_exact (P:Search) (F:Bits) (L t:Nat) (ht:t<L) :
    genRun P F L t=lift L (srun P F L t) := by
  induction t with
  | zero=>exact init_wire P F L (by omega)
  | succ t ih=>
    obtain ⟨s,h,k,l,A,B,out,hcfg,hbuf,hlen,hA,hB⟩:=ATG.PaperII.PCMSearchBuffer.exact_buffer P F L t (by omega)
    have hin:(srun P F L t).inputHead≤F.length+1:=(source_inv P F L t).2.1
    rw [hcfg] at hin
    change h≤F.length+1 at hin
    change step .decision (some (ATG.PaperII.PCMDecisionFull.code (GenSpec P))) F (genRun P F L t)=
      lift L (step .search (some (ATG.PaperII.PCMSearchTwin.code P)) F (srun P F L t))
    rw [ih (by omega),hcfg]
    by_cases hs:s<P.q
    · exact wire_step P F L s h k l A B out hs hin (read_good _ _ hA) (read_good _ _ hB) (by omega)
    · have hF:(ATG.PaperII.PCMSearchTwin.code P).q≤(ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out).state:=Nat.le_of_not_gt hs
      have hG:(ATG.PaperII.PCMDecisionFull.code (GenSpec P)).q≤
          (lift L (ATG.PaperII.PCMSearchTwin.cfg L s h k l A B out)).state:=by
        change P.q+1≤1+s
        omega
      rw [terminal_frozen hF,terminal_frozen hG]

theorem exact_wires (P:Search) (F:Bits) (L t:Nat) (ht:t<L) :
    let c:=genRun P F L t
    let v:=srun P F L t
    c.state=1+v.state ∧ c.inputHead=v.inputHead ∧
      c.workHeads.getD 2 0=v.output.length+1 ∧ c.workHeads.getD 3 0=v.output.length+1 ∧
      c.workHeads.getD 4 0=0 ∧ c.workCells.getD 2 []=inputTape L v.output ∧
      c.workCells.getD 3 []=originTape L ∧ c.workCells.getD 4 []=zeroTape L := by
  rw [gen_exact P F L t ht]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! Actual virtual input rewind follows the physical origin marker
track. No supplied input length is used in its live action. The
source work sectors are preserved here; clearing them is a separate
actual physical initialization/reset obligation. -/
def rewindAction (_ _ w v a z e:Nat) : ATG.PaperII.PCMDecisionFull.Action :=
  if z=1 then ⟨1,1,w,1,v,1,a,1,z,1,e,1⟩
  else ⟨0,1,w,1,v,1,a,0,z,0,e,1⟩

def rewindSpec : DSpec where
  q:=1
  action:=rewindAction
  pos:=by decide
  legal:=by
    intro s i w v a z e hs hi hw hv ha hz he
    unfold rewindAction
    split
    · exact ⟨by change 1≤2;decide,by change 1<3;decide,hw,by change 1<3;decide,hv,by change 1<3;decide,
      ha,by change 1<3;decide,hz,by change 1<3;decide,he,by change 1<3;decide⟩
    · exact ⟨by change 0≤2;decide,by change 1<3;decide,hw,by change 1<3;decide,hv,by change 1<3;decide,
      ha,by change 0<3;decide,hz,by change 0<3;decide,he,by change 1<3;decide⟩

def rewCfg (L s x k l h:Nat) (A B:List Nat) (out:Bits) : Config :=
  ATG.PaperII.PCMDecisionFull.cfg s x k l h h 0 A B (inputTape L out) (originTape L) (zeroTape L)

def rewStep (F:Bits) (c:Config) :=
  step .decision (some (ATG.PaperII.PCMDecisionFull.code rewindSpec)) F c

theorem rewind_one (F:Bits) (L x k l h:Nat) (A B:List Nat) (out:Bits)
    (hX:x≤F.length+1) (ho:out.length+1≤L) (hh:h≤L)
    (hw:k<A.length) (hv:l<B.length) (hA:ATG.PaperII.PCMClockSplice.Good A)
    (hB:ATG.PaperII.PCMClockSplice.Good B) :
    rewStep F (rewCfg L 0 x k l h A B out)=
      rewCfg L (if h=0 then 1 else 0) x k l (h-1) A B out := by
  unfold rewStep rewCfg
  have hM:(originTape L).getD h 0<3:=read_good _ _ (origin_good L)
  have hI:(inputTape L out).getD h 0<3:=read_good _ _ (input_good L out)
  rw [ATG.PaperII.PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by decide) (read_good _ _ hA) (read_good _ _ hB) hI hM (by simp [zeroTape])]
  have h1:=stay A k hw
  have h2:=stay B l hv
  have h3:=stay (inputTape L out) h (by rw [input_length _ _ (by omega)];omega)
  have h4:=stay (originTape L) h (by rw [origin_length];omega)
  have h5:=ATG.PaperII.PCMRight.set_same (zeroTape L) 0
  have hMstay:(originTape L).set h (if h=0 then 1 else 0)=originTape L:=by rw [←marker_at];exact h4
  rw [marker_at]
  by_cases h0:h=0
  · simp [rewindSpec,rewindAction,h0,moveInput,moveHead,Nat.min_eq_right hX]
    simpa [h0] using congrArg (fun q=>ATG.PaperII.PCMDecisionFull.cfg 1 x k l 0 0 0 A B (inputTape L out) q (zeroTape L)) hMstay
  · simp [rewindSpec,rewindAction,h0,moveInput,moveHead,Nat.min_eq_right hX]
    simpa [h0] using congrArg (fun q=>ATG.PaperII.PCMDecisionFull.cfg 0 x k l (h-1) (h-1) 0 A B (inputTape L out) q (zeroTape L)) hMstay

theorem rewind_complete (F:Bits) (L x k l h:Nat) (A B:List Nat) (out:Bits)
    (hX:x≤F.length+1) (ho:out.length+1≤L) (hh:h≤L)
    (hw:k<A.length) (hv:l<B.length) (hA:ATG.PaperII.PCMClockSplice.Good A)
    (hB:ATG.PaperII.PCMClockSplice.Good B) :
    iterate (rewStep F) (rewCfg L 0 x k l h A B out) (h+1)=
      rewCfg L 1 x k l 0 A B out := by
  induction h with
  | zero=>exact rewind_one F L x k l 0 A B out hX ho hh hw hv hA hB
  | succ h ih=>
    calc
      _=iterate (rewStep F) (rewCfg L 0 x k l (h+1) A B out) (1+(h+1)):=by congr 1<;>omega
      _=_:=by
        rw [ATG.PaperII.SourcePackedWhole.iter_add]
        change iterate (rewStep F) (rewStep F (rewCfg L 0 x k l (h+1) A B out)) (h+1)=_
        rw [rewind_one F L x k l (h+1) A B out hX ho hh hw hv hA hB]
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
        exact ih (by omega)

#print axioms gen_exact
#print axioms exact_wires
#print axioms rewind_one
#print axioms rewind_complete
end ATG.PaperII.SourceGeneratorWireWhole
