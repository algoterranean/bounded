import PaperIIPCMClosure
import PaperIIPCMSearchTwin
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMIOUSZero1068
open PaperI.Native Loader PCMClockedChecker PCMClocked PCMClosure PCMEnum PCMNumericTrace
open PCMNativeCert
open PCMSearchTwin (Spec code row code_legal cfg step_live initial_cfg)
open PCMClockSplice (zeroTape)

def zeroSpec:PCMSearchTwin.Spec where
  q:=1
  action:=fun _ _ a b=>⟨1,1,a,1,b,1,2⟩
  pos:=by decide
  legal:=by intros;simp_all

def zeroCode:Word:=markedCode .search (code zeroSpec)

theorem zero_first (j:Nat):
    ∃ c,firstAccept zeroCode (PCMBatch.unaryInput j) c=some (mark []) :=by
  let C:=code zeroSpec
  let F:=List.replicate j true
  let z0:=initial .search (some C) 1
  let Z:=makeChain (step .search (some C) F) z0 1
  have hs:step .search (some C) F z0=cfg 1 1 0 0 0 (zeroTape 1) (zeroTape 1) [true]:=by
    dsimp [z0,C]
    rw [initial_cfg,step_live _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rfl
  have hZ:Z=[z0,step .search (some C) F z0]:=rfl
  have hLast:Z.getD 1 z0=cfg 1 1 0 0 0 (zeroTape 1) (zeroTape 1) [true]:=by rw [hZ];exact hs
  have hRow:RowsSem .search (some C) F 1 Z:=
    ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have hFirst:firstTerminalRows .search C F 1 Z:=by
    refine ⟨hRow,by decide,?_,?_⟩
    · intro i hi
      have h0:i=0:=by omega
      subst i
      rw [hZ]
      change z0.state<C.q
      change (initial .search (some (code zeroSpec)) 1).state<1
      rw [initial_cfg]
      decide
    · left
      change (Z.getD 1 z0).state=C.q
      rw [hLast]
      rfl
  have hEnd:(Z.getD 1 z0).state=C.q:=by rw [hLast];rfl
  obtain ⟨c,hc⟩:=firstAccept_complete (E:=zeroCode) (raw:=F) (C:=C) (Z:=Z) (t:=1)
    (serialize_exact .search _ (code_legal _)) hFirst hEnd
  refine ⟨c,?_⟩
  rw [hLast] at hc
  exact hc

theorem zero_bound (j:Nat):codeBound zeroCode j=some 0:=by
  classical
  obtain ⟨c,hc⟩:=zero_first j
  have hx:∃ B c raw w,firstAccept zeroCode (PCMBatch.unaryInput j) c=some w ∧
      unmark w=some raw ∧ B=wordCode raw:=
    ⟨0,c,[],mark [],hc,unmark_mark _,rfl⟩
  unfold codeBound
  rw [dif_pos hx]
  obtain ⟨c',raw,w,hc',hw,hB⟩:=Classical.choose_spec hx
  have he:w=mark []:=firstAccept_unique hc' hc
  rw [he,unmark_mark] at hw
  have hr:raw=[]:=(Option.some.inj hw).symm
  rw [hr] at hB
  exact congrArg some hB

theorem zero_PC:PC (fun _=>some 0):=⟨zeroCode,zero_bound⟩

#print axioms zero_first
#print axioms zero_PC
end ATG.PaperII.PCMIOUSZero1068
