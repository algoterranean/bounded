import PaperIISourceRecursionVirtualRun
import PaperIIPCMPackedDrainList
set_option maxHeartbeats 800000
namespace ATG.PaperII.SourceRecursionDrain
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMClockSplice (Good read_good)
open PCMNativePhaseList (Phase offset spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (Packed)
open PCMSimulatedPrefix (H D)
open SourceRecursionShift (startCfg physicalCfg)
open SourceVirtualInput (inputTape)
open PCMSearchBuffer (digit)
open PCMCutoff (iter iter_add)

def sourceSlot (role:Bool):Nat:=if role then 4 else 2
def advanceSpec : PCMSearchTwin.Spec where
  q:=5
  action:=fun s _ w v=>⟨s+1,1,w,2,v,1,0⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv];omega

def phases (M role:Bool):List Phase:=
  List.replicate (sourceSlot role) (PCMPackedDrainList.skipPhase M)++[(advanceSpec,M),PCMPackedDrainList.drainPhase M]

theorem advance_run (G:Word)(T h k l n:Nat)(A B:List Nat)(out:Word)
    (hn:n≤5)(hh:h≤G.length+1)(gA:Good A)(gB:Good B):
    run advanceSpec G (cfg T 0 h k l A B out) n=cfg T n h (k+n) l A B out:=by
  induction n with
  | zero=>simp [run,iter]
  | succ n ih=>
    change step .search (some (code advanceSpec)) G (run advanceSpec G (cfg T 0 h k l A B out) n)=_
    rw [ih (by omega),step_live _ _ _ _ _ _ _ _ _ _ (by change n<5;omega) (read_good _ _ gA) (read_good _ _ gB)]
    simp [advanceSpec,moveInput,moveHead,hh,appendAction,Nat.add_assoc]

theorem input_data (L:Nat)(F:Word)(j:Nat)(hj:j<F.length):
    (inputTape L F).getD (j+1) 0=digit (F.getD j false):=by
  simp only [inputTape,List.getD_eq_getElem?_getD,List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [List.getElem?_eq_getElem hj]
theorem input_eof (L:Nat)(F:Word)(h:F.length+1≤L):
    (inputTape L F).getD (F.length+1) 0=0:=by
  simp [inputTape,List.getD_eq_getElem?_getD,List.getElem?_append_right]
theorem emit_prefix (G F:Word)(T b L h k j:Nat)(A B:List Nat)
    (hh:h≤G.length+1)(gB:Good B)(hF:F.length+1≤L)(hj:j≤F.length)
    (S:Sector A b L 0 (fun i=>(inputTape L F).getD i 0)):
    iter (step .search (some (code PCMOutputDrain.spec)) G)
      (cfg T 0 h (cell b 1) k A B []) (2*j)=cfg T 0 h (cell b (j+1)) k A B (F.take j):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    have hd:A.getD (cell b (j+1)) 0=digit (F.getD j false):=
      (S.cells (j+1) (by omega)).trans (input_data L F j (by omega))
    rw [show 2*(j+1)=2*j+2 by omega,iter_add,ih (by omega),
      PCMOutputDrain.emitBit _ _ _ _ _ _ _ _ _ _ hh S.good gB hd]
    have he:=List.take_succ_eq_append_getElem (show j<F.length by omega)
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j<F.length by omega)]
    rfl

theorem emit_all (G F:Word)(T b L h k:Nat)(A B:List Nat)
    (hh:h≤G.length+1)(gB:Good B)(hF:F.length+1≤L)
    (S:Sector A b L 0 (fun i=>(inputTape L F).getD i 0)):
    run PCMOutputDrain.spec G (cfg T 0 h (cell b 1) k A B []) (2*F.length+1)=
      cfg T PCMOutputDrain.spec.q h (cell b (F.length+1)) k A B (mark F):=by
  have hz:A.getD (cell b (F.length+1)) 0=0:=(S.cells _ hF).trans (input_eof L F hF)
  unfold run
  rw [iter,emit_prefix _ _ _ _ _ _ _ _ _ _ hh gB hF (by omega) S,List.take_length]
  exact PCMOutputDrain.emitZero _ _ _ _ _ _ _ _ _ hh S.good gB hz

theorem active_sector (role:Bool)(A:List Nat)(b L ext:Nat)(F:Word)
    (h:Packed A b L (H (startCfg role L ext F)) (D (startCfg role L ext F))):
    Sector A (sectorOffset b L (sourceSlot role)) L 0 (fun j=>(inputTape L F).getD j 0):=by
  cases role
  · exact h 2 (by decide)
  · exact h 4 (by decide)

/-- Drain real surviving input sector, including the correct initial
origin skip. No invented final result or extra output markers. -/
theorem drainSegment (pre post:List Phase)(M role:Bool)(G:Word)(T L ext l:Nat)
    (A B:List Nat)(F:Word)(hh:ext≤G.length+1)(gB:Good B)(hF:F.length+1≤L)
    (pack:Packed A 0 L (H (startCfg role L ext F)) (D (startCfg role L ext F))):
    ∃ n≤8*L+2*F.length+26,
      iter (step .search (some (code (spec (pre++phases M role++post)))) G)
      (cfg2 M T (offset pre) ext 0 l A B []) n=
      cfg2 M T (offset (pre++phases M role)) ext
        (cell (sectorOffset 0 L (sourceSlot role)) (F.length+1)) l A B (mark F):=by
  let i:=sourceSlot role
  let ap:Phase:=(advanceSpec,M)
  let dp:=PCMPackedDrainList.drainPhase M
  let pre1:=pre++List.replicate i (PCMPackedDrainList.skipPhase M)
  let pre2:=pre1++[ap]
  let full:=pre++phases M role++post
  have hi:i≤4:=by cases role<;>decide
  have gA:Good A:=(pack 0 (by decide)).good
  have sectors:∀ j < i,∃ h' D',Sector A (sectorOffset 0 L (0+j)) L h' D':=by
    intro j hj;exact ⟨_,_,by simpa using pack j (by omega)⟩
  obtain ⟨u,hu,hU⟩:=PCMPackedDrainList.skipMany pre ([ap,dp]++post) M G T L ext l 0 i A B [] hh gA gB sectors
  have hU':iter (step .search (some (code (spec full))) G) (cfg2 M T (offset pre) ext 0 l A B []) u=
      cfg2 M T (offset pre1) ext (sectorOffset 0 L i) l A B []:=by
    simpa [full,pre1,phases,i,ap,dp,sectorOffset,List.append_assoc] using hU
  have adv:run ap.1 G (cfg T 0 ext (sectorOffset 0 L i) l A B []) 5=
      cfg T ap.1.q ext (cell (sectorOffset 0 L i) 1) l A B []:=by
    simpa [ap,advanceSpec,cell] using advance_run G T ext (sectorOffset 0 L i) l 5 A B [] (by decide) hh gA gB
  obtain ⟨v,hv,hV⟩:=transfer pre1 ap (dp::post) G T ext (sectorOffset 0 L i) l 5 ext
    (cell (sectorOffset 0 L i) 1) l A B A B [] [] gA gB adv
  have hV':iter (step .search (some (code (spec full))) G) (cfg2 M T (offset pre1) ext (sectorOffset 0 L i) l A B []) v=
      cfg2 M T (offset pre2) ext (cell (sectorOffset 0 L i) 1) l A B []:=by
    simpa [full,pre2,pre1,phases,i,ap,dp,List.append_assoc] using hV
  obtain ⟨w,hw,hW⟩:=transfer pre2 dp post G T ext (cell (sectorOffset 0 L i) 1) l (2*F.length+1)
    ext (cell (sectorOffset 0 L i) (F.length+1)) l A B A B [] (mark F) gA gB
    (emit_all G F T (sectorOffset 0 L i) L ext l A B hh gB hF (active_sector role A 0 L ext F pack))
  have hW':iter (step .search (some (code (spec full))) G) (cfg2 M T (offset pre2) ext (cell (sectorOffset 0 L i) 1) l A B []) w=
      cfg2 M T (offset (pre++phases M role)) ext (cell (sectorOffset 0 L i) (F.length+1)) l A B (mark F):=by
    simpa [full,pre2,pre1,phases,i,ap,dp,List.append_assoc] using hW
  refine ⟨u+v+w,?_,?_⟩
  · have hb:i*(2*L+5)≤4*(2*L+5):=Nat.mul_le_mul_right _ hi
    omega
  · change iter (step .search (some (code (spec full))) G) _ _=_
    rw [iter_add,iter_add,hU',hV',hW']

#print axioms input_data
#print axioms input_eof
#print axioms emit_all
#print axioms active_sector
#print axioms drainSegment
end ATG.PaperII.SourceRecursionDrain
