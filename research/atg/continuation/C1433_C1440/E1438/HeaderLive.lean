import WidenHeaderLink
/-! Strict live-prefix of actual raw widened header emission and of its
true-origin silent-preparation wrapper, for verified row-body linkage. -/
namespace ATG.PaperII.HeaderLive1438
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.EmitHeader1438 (C)
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
set_option linter.unusedSimpArgs false

theorem state_of (T s h:Nat) (f g:Nat→Nat) (o:Bits):(C T s h f g o).state=s:=rfl

theorem emitter_live (D:Bits) (q T j:Nat) (f g:Nat→Nat) (o:Bits) (hf:f 0<3) (hg:g 0<3) (hj:j<2*q+6):
    (iterate (step .search (some EmitHeader1438.code) (widthHeader q++D)) (C T 0 (q+2) f g o) j).state<4:=by
  let G:=step .search (some EmitHeader1438.code) (widthHeader q++D)
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have h0:iterate G (C T 0 (q+2) f g o) (q+2)=C T 0 0 f g o:=by simpa using EmitHeader1438.rewind_all _ T (q+2) (q+2) f g o hf hg (Nat.le_refl _) hh
  have h1:iterate G (C T 0 0 f g o) 1=C T 1 1 f g o:=EmitHeader1438.origin _ T f g o hf hg
  have h2:=EmitHeader1438.copy_all D q q T f g o hf hg (Nat.le_refl _)
  have h3:iterate G (C T 1 (q+1) f g (o++List.replicate q true)) 1=C T 2 (q+2) f g ((o++List.replicate q true)++[true]):=EmitHeader1438.delimiter D q T f g _ hf hg
  have h4:iterate G (C T 2 (q+2) f g ((o++List.replicate q true)++[true])) 1=C T 3 (q+2) f g (((o++List.replicate q true)++[true])++[true]):=EmitHeader1438.extra D q T f g _ hf hg
  change (iterate G (C T 0 (q+2) f g o) j).state<4
  by_cases hz:j≤q+2
  · rw [EmitHeader1438.rewind_all _ _ _ _ f g o hf hg hz hh,state_of];decide
  · by_cases hp:j≤2*q+3
    · let k:=j-(q+3)
      have hk:k≤q:=by dsimp [k];omega
      rw [show j=(q+2+1)+k by dsimp [k];omega,iterate_add,iterate_add,h0,h1,EmitHeader1438.copy_all D q k T f g o hf hg hk,state_of];decide
    · by_cases he:j=2*q+4
      · rw [show j=((q+2+1)+q)+1 by omega,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,state_of];decide
      · rw [show j=(((q+2+1)+q)+1)+1 by omega,iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4,state_of];decide

theorem live (D:Bits) (q T j:Nat) (hq:0<q) (hT:q+2≤T) (hj:j<WidenHeaderLink1438.elapsed q):
    (iterate (step .search (some WidenHeaderLink1438.code) (widthHeader q++D)) (initial .search (some WidenHeaderLink1438.code) T) j).state<90:=by
  let F:=widthHeader q++D
  let A:=SilentProjection1438.prep
  let c:=initial .search (some A) T
  by_cases h:j<HeaderWidthMode1430.elapsed q
  · change (iterate (step .search (some (branchCode A EmitHeader1438.code 0 5)) F) c j).state<90
    rw [prefix_iter _ _ _ _ _ _ T 0 j SilentProjection1438.prep_legal (initial_inv _ _ _ _) (by change 0<86;decide)
      (fun k hk=>SilentProjection1438.prep_live D q T k hq hT (by omega))]
    have hs:=SilentProjection1438.prep_live D q T j hq hT h
    change (iterate (step .search (some A) F) c j).state<A.q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<86 at hs
    omega
  · let k:=j-HeaderWidthMode1430.elapsed q
    have hk:k<2*q+6:=by dsimp [k,WidenHeaderLink1438.elapsed] at *;omega
    rw [show j=HeaderWidthMode1430.elapsed q+k by dsimp [k];omega,iterate_add,WidenHeaderLink1438.linked_prefix D q T hq hT]
    change (iterate (step .search (some (branchCode A EmitHeader1438.code 0 5)) F) (shiftConfig A.q (WidenHeaderLink1438.ready q T)) k).state<90
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ SilentProjection1438.prep_legal EmitHeader1438.legal (WidenHeaderLink1438.ready_inv D q T)]
    have hs:=emitter_live D q T k (WidenHeaderLink1438.f q) (WidenHeaderLink1438.g q) [] (WidenHeaderLink1438.f_lt q 0) (WidenHeaderLink1438.g_lt q 0) hk
    change (iterate (step .search (some EmitHeader1438.code) F) (WidenHeaderLink1438.ready q T) k).state<4 at hs
    change 86+(iterate (step .search (some EmitHeader1438.code) F) (WidenHeaderLink1438.ready q T) k).state<90
    omega

theorem first (D:Bits) (q T B:Nat) (hq:0<q) (hT:q+2≤T) (hB:WidenHeaderLink1438.elapsed q≤B):
    firstTerminal (step .search (some WidenHeaderLink1438.code) (widthHeader q++D)) WidenHeaderLink1438.code.q (initial .search (some WidenHeaderLink1438.code) T) B=some (WidenHeaderLink1438.elapsed q):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>live D q T j hq hT hj⟩
  rw [WidenHeaderLink1438.run D q T hq hT]
  exact Nat.le_refl _

#print axioms emitter_live
#print axioms first
end ATG.PaperII.HeaderLive1438
