import OriginalHeader
import WidthBodyLink
/-! Actual linked raw descriptor state-count loader and the first destructive
halving pass. The first source is run at the true original initial
configuration; its terminal is redirected to the physical halver entry. -/
namespace ATG.PaperII.HeaderHalveLink1357
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal branch_chain suffix_iteration)
open ATG.PaperII.CanonicalDeadline1284 (iterate_inv)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.UnaryHalve1349 (cfg halve_run)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)
set_option maxRecDepth 10000

def code:Code:=branchCode OriginalHeader1357.code UnaryHalve1349.code 0 5

theorem legal:Legal .search code:=
  branch_legal _ _ _ _ OriginalHeader1357.code_legal UnaryHalve1349.code_legal (by decide) (by decide)

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

theorem linked_prefix (D:Bits) (q T:Nat) (hT:q+1≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T)
      (OriginalHeader1357.loadTime q)=shiftConfig 3 (cfg T 0 (q+2) 0 0 (countCell (q+1)) (countCell 0)):=by
  let C:=OriginalHeader1357.code
  let F:=widthHeader q++D
  let t:=OriginalHeader1357.loadTime q
  let c:=initial .search (some C) T
  have hc:initial .search (some code) T=c:=by
    simp [c,C,initial,code,branchCode,OriginalHeader1357.code,UnaryHalve1349.code]
  have hi:Inv .search (some C) F T 0 c:=initial_inv _ _ _ _
  have hl:∀ j<t,((makeChain (step .search (some C) F) c t).getD j c).state<C.q:=by
    intro j hj
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain]
    exact OriginalHeader1357.loader_live D q T j hT hj
  have hz:c.state<C.q:=by
    have h:=OriginalHeader1357.loader_live D q T 0 hT (by unfold OriginalHeader1357.loadTime;omega)
    exact h
  have hchain:=branch_chain C UnaryHalve1349.code F c 0 5 T 0 t
    OriginalHeader1357.code_legal hi hl hz
  have hlen:t<(makeChain (step .search (some C) F) c t).length:=by simp [makeChain_length]
  have hlast:(makeChain (step .search (some C) F) c t).getD t c=
      cfg T 3 (q+2) 0 0 (countCell (q+1)) (countCell 0):=by
    rw [←iterate_chain]
    exact OriginalHeader1357.loader_run D q T hT
  rw [hc]
  change iterate (step .search (some (branchCode C UnaryHalve1349.code 0 5)) F) c t=_
  rw [iterate_chain,hchain,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlen]
  have hlast':(makeChain (step .search (some C) F) c t)[t]=
      cfg T 3 (q+2) 0 0 (countCell (q+1)) (countCell 0):=by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen] using hlast
  simp only [Option.map_some,Option.getD_some,hlast']
  rfl

theorem ready_inv (D:Bits) (q T:Nat) (hT:q+1≤T):
    Inv .search (some UnaryHalve1349.code) (widthHeader q++D) T
      (OriginalHeader1357.loadTime q) (cfg T 0 (q+2) 0 0 (countCell (q+1)) (countCell 0)):=by
  have hi:=iterate_inv .search OriginalHeader1357.code (widthHeader q++D)
    T (OriginalHeader1357.loadTime q) (serialize_exact _ _ OriginalHeader1357.code_legal)
  rw [OriginalHeader1357.loader_run D q T hT] at hi
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=hi
  exact ⟨by change 0≤5;decide,h1,h2,h3,h4,h5,h6⟩

/-- One actual linked execution, no standalone register initialization.
Raw descriptor body remains untouched and available at the old input cursor. -/
theorem run (D:Bits) (q T:Nat) (hT:q+2≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (4*q+9)=
      shiftConfig 3 (cfg T 4 (q+2) 0 0 (countCell 0) (countCell ((q+1)/2))):=by
  let F:=widthHeader q++D
  let c:=cfg T 0 (q+2) 0 0 (countCell (q+1)) (countCell 0)
  let t:=OriginalHeader1357.loadTime q
  let u:=2*(q+1)+4
  have ht:4*q+9=t+u:=by dsimp [t,u,OriginalHeader1357.loadTime];omega
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  rw [ht,iterate_add,linked_prefix D q T (by omega)]
  change iterate (step .search (some (branchCode OriginalHeader1357.code UnaryHalve1349.code 0 5)) F)
    (shiftConfig OriginalHeader1357.code.q c) u=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ OriginalHeader1357.code_legal UnaryHalve1349.code_legal
    (ready_inv D q T (by omega)),halve_run F T (q+1) (q+2) hT hh]
  rfl

def control (q T:Nat) (D:Bits):Bool:=
  decide (iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (4*q+9)=
      shiftConfig 3 (cfg T 4 (q+2) 0 0 (countCell 0) (countCell ((q+1)/2))))
example : control 0 2 []=true := by native_decide
example : control 1 3 [true,false]=true := by native_decide
example : control 7 9 [false,true]=true := by native_decide
example : control 16 18 [true,true,false]=true := by native_decide
#print axioms legal
#print axioms linked_prefix
#print axioms run
end ATG.PaperII.HeaderHalveLink1357
