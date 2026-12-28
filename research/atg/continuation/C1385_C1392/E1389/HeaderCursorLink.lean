import CursorCycle
import OriginalHeader
import OriginalHeader
/-! True origin raw header linked to one fixed arbitrary-length cyclic
halving controller. No externally preloaded counter or chosen number of
passes. The native output is exact unary binary width. -/
namespace ATG.PaperII.HeaderCursorLink1389
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal branch_chain suffix_iteration)
open ATG.PaperII.CanonicalDeadline1284 (iterate_inv)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.UnaryHalve1349 (cfg)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)
set_option maxRecDepth 10000

def code:Code:=branchCode OriginalHeader1357.code CursorCycle1389.code 0 19

theorem legal:Legal .search code:=
  branch_legal _ _ _ _ OriginalHeader1357.code_legal CursorCycle1389.legal (by decide) (by decide)

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

theorem linked_prefix (D:Bits) (q T:Nat) (hT:q+1≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T)
      (OriginalHeader1357.loadTime q)=shiftConfig 3 (CyclicHalve1374.start false T (q+2) (q+1)):=by
  let A:=OriginalHeader1357.code
  let F:=widthHeader q++D
  let t:=OriginalHeader1357.loadTime q
  let c:=initial .search (some A) T
  have hc:initial .search (some code) T=c:=by rfl
  have hi:Inv .search (some A) F T 0 c:=initial_inv _ _ _ _
  have hl:∀ j<t,((makeChain (step .search (some A) F) c t).getD j c).state<A.q:=by
    intro j hj
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain]
    exact OriginalHeader1357.loader_live D q T j hT hj
  have hz:c.state<A.q:=by
    exact OriginalHeader1357.loader_live D q T 0 hT (by unfold OriginalHeader1357.loadTime;omega)
  have hchain:=branch_chain A CursorCycle1389.code F c 0 19 T 0 t
    OriginalHeader1357.code_legal hi hl hz
  have hlen:t<(makeChain (step .search (some A) F) c t).length:=by simp [makeChain_length]
  have hlast:(makeChain (step .search (some A) F) c t).getD t c=
      cfg T 3 (q+2) 0 0 (countCell (q+1)) (countCell 0):=by
    rw [←iterate_chain]
    exact OriginalHeader1357.loader_run D q T hT
  rw [hc]
  change iterate (step .search (some (branchCode A CursorCycle1389.code 0 19)) F) c t=_
  rw [iterate_chain,hchain,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlen]
  have hlast':(makeChain (step .search (some A) F) c t)[t]=
      cfg T 3 (q+2) 0 0 (countCell (q+1)) (countCell 0):=by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen] using hlast
  simp only [Option.map_some,Option.getD_some,hlast']
  rfl

theorem ready_inv (D:Bits) (q T:Nat) (hT:q+1≤T):
    Inv .search (some CursorCycle1389.code) (widthHeader q++D) T
      (OriginalHeader1357.loadTime q) (CyclicHalve1374.start false T (q+2) (q+1)):=by
  have hi:=iterate_inv .search OriginalHeader1357.code (widthHeader q++D)
    T (OriginalHeader1357.loadTime q) (serialize_exact _ _ OriginalHeader1357.code_legal)
  rw [OriginalHeader1357.loader_run D q T hT] at hi
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=hi
  exact ⟨by change 0≤19;decide,h1,h2,h3,h4,h5,h6⟩

def elapsed (q:Nat):Nat:=OriginalHeader1357.loadTime q+CyclicHalve1374.time (q+1)

theorem run (D:Bits) (q T:Nat) (hT:q+2≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (elapsed q)=
      shiftConfig 3 (CursorCycle1389.staged (CountedCycle1381.out (CyclicHalve1374.stop (CyclicHalve1374.finalMir false (q+1)) T (q+2) 1) (List.replicate (width q) true))):=by
  let F:=widthHeader q++D
  let c:=CyclicHalve1374.start false T (q+2) (q+1)
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  rw [elapsed,iterate_add,linked_prefix D q T (by omega)]
  change iterate (step .search (some (branchCode OriginalHeader1357.code CursorCycle1389.code 0 19)) F)
    (shiftConfig OriginalHeader1357.code.q c) (CyclicHalve1374.time (q+1))=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ OriginalHeader1357.code_legal CursorCycle1389.legal
    (ready_inv D q T (by omega))]
  have hOld:Inv .search (some CountedCycle1381.code) F T (OriginalHeader1357.loadTime q) c:=by
    obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ready_inv D q T (by omega)
    exact ⟨by change 0≤19;decide,h1,h2,h3,h4,h5,h6⟩
  change shiftConfig 3 (iterate (step .search (some CursorCycle1389.code) F) (CursorCycle1389.staged c) (CyclicHalve1374.time (q+1)))=_
  rw [CursorCycle1389.iter_map F c T (OriginalHeader1357.loadTime q) _ hOld]
  change shiftConfig 3 (CursorCycle1389.staged (iterate (step .search (some CountedCycle1381.code) F) (CountedCycle1381.out (CyclicHalve1374.start false T (q+2) (q+1)) []) (CyclicHalve1374.time (q+1))))=_
  rw [CountedCycle1381.run_log false F T (q+2) (q+1) [] hT (by omega) hh,CyclicHalve1374.finalN_exact]
  rfl

theorem elapsed_linear (q:Nat):elapsed q≤14*q+19:=by
  have h:=CyclicHalve1374.time_bound (q+1)
  unfold elapsed OriginalHeader1357.loadTime
  omega

def control (q T:Nat) (D:Bits):Bool:=
  decide (iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (elapsed q)=
      shiftConfig 3 (CursorCycle1389.staged (CountedCycle1381.out (CyclicHalve1374.stop (CyclicHalve1374.finalMir false (q+1)) T (q+2) 1) (List.replicate (width q) true))))
example:control 0 2 []=true:=by native_decide
example:control 1 3 [true,false]=true:=by native_decide
example:control 7 9 [false,true]=true:=by native_decide
example:control 31 33 [true,true,false]=true:=by native_decide
#print axioms legal
#print axioms linked_prefix
#print axioms run
#print axioms elapsed_linear
end ATG.PaperII.HeaderCursorLink1389
