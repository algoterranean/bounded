import PaperIIPCMSearchWrapper

/-! Actual combined post-accept suffix in the single native search
wrapper. Starting at the accepted stopped source state and real
packed head zero, traverse sector 0 and 1, advance to sector 2's
first data cell, and only then physically emit its genuine bits. -/
namespace ATG.PaperII.PCMSearchSuffix
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMSearchWrapper (Twin spec skip1 skip2 advanceO drainO q)
open PCMSearchPhase (cfg2 lift run)
open PCMFiveSector (offset adjacent)
open PCMSearchBuffer (buffer)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)

theorem acceptSuffix (P : Twin) (M : Bool) (F : Word) (T L h k : Nat)
    (A B : List Nat) (out : Word) (H0 H1 : Nat) (D0 D1 : Nat→Nat)
    (hh:h≤F.length+1) (gB:Good B) (ho:out.length≤L)
    (S0:Sector A (offset 0 L 0) L H0 D0) (S1:Sector A (offset 0 L 1) L H1 D1)
    (S2:Sector A (offset 0 L 2) L out.length (fun j=>(buffer L out).getD j 0)) :
    ∃ t,t≤4*L+2*out.length+15 ∧
      iter (step .search (some (code (spec P M))) F) (cfg2 M T P.q h 0 k A B []) t=
        cfg2 M T (q P) h (cell (offset 0 L 2) out.length) k A B (mark out) := by
  let f:=step .search (some (code (spec P M))) F
  let c0:=cfg2 M T P.q h 0 k A B []
  let b1:=offset 0 L 1
  let b2:=offset 0 L 2
  have gA:Good A:=S0.good
  have h0:iter f c0 1=cfg2 M T (skip1 P) h 0 k A B []:=PCMSearchWrapper.enter P M F T h 0 k A B hh gA gB
  have hskip0:run PCMOutputSkip.spec F (cfg T 0 h 0 k A B []) (2*L+5)=
      cfg T PCMOutputSkip.spec.q h b1 k A B []:=by
    have hx:=PCMOutputSkip.skipAll F T (offset 0 L 0) L h k H0 A B [] D0 hh gB S0
    rw [adjacent] at hx
    simpa [run,offset,b1] using hx
  have hterm0:PCMOutputSkip.spec.q≤(run PCMOutputSkip.spec F (cfg T 0 h 0 k A B []) (2*L+5)).state:=by
    rw [hskip0];exact Nat.le_refl _
  obtain ⟨t1,ht1,hr1⟩:=PCMSearchPhase.until_terminal (spec P M) PCMOutputSkip.spec M (skip1 P)
    (PCMSearchWrapper.skip1_at P M) F T 0 h 0 k A B [] gA gB (2*L+5) hterm0
  rw [hskip0,PCMSearchPhase.lift_cfg] at hr1
  have hr1':iter f (cfg2 M T (skip1 P) h 0 k A B []) t1=cfg2 M T (skip2 P) h b1 k A B []:=by
    simpa [skip1,skip2,PCMOutputSkip.spec] using hr1
  have hskip1:run PCMOutputSkip.spec F (cfg T 0 h b1 k A B []) (2*L+5)=
      cfg T PCMOutputSkip.spec.q h b2 k A B []:=by
    have hx:=PCMOutputSkip.skipAll F T b1 L h k H1 A B [] D1 hh gB S1
    change iter (step .search (some (code PCMOutputSkip.spec)) F) (cfg T 0 h b1 k A B []) (2*L+5)=
      cfg T PCMOutputSkip.spec.q h (stop (offset 0 L 1) L) k A B [] at hx
    rw [adjacent] at hx
    exact hx
  have hterm1:PCMOutputSkip.spec.q≤(run PCMOutputSkip.spec F (cfg T 0 h b1 k A B []) (2*L+5)).state:=by
    rw [hskip1];exact Nat.le_refl _
  obtain ⟨t2,ht2,hr2⟩:=PCMSearchPhase.until_terminal (spec P M) PCMOutputSkip.spec M (skip2 P)
    (PCMSearchWrapper.skip2_at P M) F T 0 h b1 k A B [] gA gB (2*L+5) hterm1
  rw [hskip1,PCMSearchPhase.lift_cfg] at hr2
  have hr2':iter f (cfg2 M T (skip2 P) h b1 k A B []) t2=cfg2 M T (advanceO P) h b2 k A B []:=by
    simpa [skip2,advanceO,PCMOutputSkip.spec] using hr2
  have h3:iter f (cfg2 M T (advanceO P) h b2 k A B []) 3=
      cfg2 M T (drainO P) h (cell b2 0) k A B []:=by
    have h:=PCMSearchWrapper.advance P M F T h b2 k 3 A B (by decide) hh gA gB
    simpa [advanceO,drainO,cell] using h
  have hDrain:run PCMOutputDrain.spec F (cfg T 0 h (cell b2 0) k A B []) (2*out.length+1)=
      cfg T PCMOutputDrain.spec.q h (cell b2 out.length) k A B (mark out):=
    PCMOutputDrain.emitAll F T b2 L h k A B out hh gB ho S2
  have htermD:PCMOutputDrain.spec.q≤(run PCMOutputDrain.spec F (cfg T 0 h (cell b2 0) k A B []) (2*out.length+1)).state:=by
    rw [hDrain];exact Nat.le_refl _
  obtain ⟨t4,ht4,hr4⟩:=PCMSearchPhase.until_terminal (spec P M) PCMOutputDrain.spec M (drainO P)
    (PCMSearchWrapper.drain_at P M) F T 0 h (cell b2 0) k A B [] gA gB (2*out.length+1) htermD
  rw [hDrain,PCMSearchPhase.lift_cfg] at hr4
  have hr4':iter f (cfg2 M T (drainO P) h (cell b2 0) k A B []) t4=
      cfg2 M T (q P) h (cell b2 out.length) k A B (mark out):=by
    simpa [drainO,q,PCMOutputDrain.spec] using hr4
  have h01:iter f c0 (1+t1)=cfg2 M T (skip2 P) h b1 k A B []:=by rw [iter_add,h0,hr1']
  have h012:iter f c0 (1+t1+t2)=cfg2 M T (advanceO P) h b2 k A B []:=by rw [iter_add,h01,hr2']
  have h0123:iter f c0 (1+t1+t2+3)=cfg2 M T (drainO P) h (cell b2 0) k A B []:=by rw [iter_add,h012,h3]
  exact ⟨1+t1+t2+3+t4,by omega,by change iter f c0 _=_;rw [iter_add,h0123,hr4']⟩

#print axioms acceptSuffix
end ATG.PaperII.PCMSearchSuffix
