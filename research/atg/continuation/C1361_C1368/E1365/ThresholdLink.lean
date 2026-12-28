import ThresholdNative
import WidthBodyLink
/-! Actual conditional continuation into the appropriate physical halving
pass. The threshold's YES is a live branch; NO exits the combined table
without changing either register. -/
namespace ATG.PaperII.ThresholdLink1365
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal branch_chain suffix_iteration)
open ATG.PaperII.ThresholdNative1365 (C orient exitState)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.UnaryHalve1349 (cfg flip_cfg halve_run mirror_halve_run)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)

def halve (mir:Bool):Code:=if mir then UnaryHalve1349.mirrorCode else UnaryHalve1349.code

theorem halve_legal (mir:Bool):Legal .search (halve mir):=by
  cases mir
  · exact UnaryHalve1349.code_legal
  · exact UnaryHalve1349.mirror_legal

def code (mir:Bool):Code:=branchCode (ThresholdNative1365.code mir) (halve mir) 0 5

theorem legal (mir:Bool):Legal .search (code mir):=
  branch_legal _ _ _ _ (ThresholdNative1365.legal _) (halve_legal _) (by cases mir <;> decide) (by cases mir <;> decide)

theorem q_eq (mir:Bool):(code mir).q=9:=by cases mir <;> rfl

theorem threshold_link (mir:Bool) (F:Bits) (T h n i:Nat) (hT:2≤T) (hh:h≤F.length+1)
    (hi:Inv .search (some (ThresholdNative1365.code mir)) F T i (C mir T 0 h 0 n)):
    iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) 4=
      C mir T (if 2≤n then 5 else 10) h 0 n:=by
  let A:=ThresholdNative1365.code mir
  let B:=halve mir
  let c:=C mir T 0 h 0 n
  have hl:∀ j<4,((makeChain (step .search (some A) F) c 4).getD j c).state<A.q:=by
    intro j hj
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain]
    exact ThresholdNative1365.live mir F T h n j hT hh hj
  have hz:c.state<A.q:=by rw [show c=C mir T 0 h 0 n by rfl,ThresholdNative1365.state_of];change 0<5;decide
  have hc:=branch_chain A B F c 0 5 T i 4 (ThresholdNative1365.legal _) hi hl hz
  have hlen:4<(makeChain (step .search (some A) F) c 4).length:=by simp [makeChain_length]
  have hlast:(makeChain (step .search (some A) F) c 4).getD 4 c=C mir T (exitState n) h 0 n:=by
    rw [←iterate_chain]
    exact ThresholdNative1365.run mir F T h n hT hh
  change iterate (step .search (some (branchCode A B 0 5)) F) c 4=_
  rw [iterate_chain,hc,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlen]
  have hlast':(makeChain (step .search (some A) F) c 4)[4]=C mir T (exitState n) h 0 n:=by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen] using hlast
  simp only [Option.map_some,Option.getD_some,hlast']
  by_cases hn:2≤n <;> cases mir <;> simp [A,C,orient,exitState,hn,branchCfg,ATG.PaperII.Comparator.branchDest,ThresholdNative1365.code,cfg,UnaryHalve1349.flipCfg]

theorem ready_inv (mir:Bool) (F:Bits) (T h n i:Nat)
    (hi:Inv .search (some (ThresholdNative1365.code mir)) F T i (C mir T 0 h 0 n)):
    Inv .search (some (halve mir)) F T i (C mir T 0 h 0 n):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=hi
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  rw [ThresholdNative1365.state_of]
  exact Nat.zero_le _

theorem ready_eq (mir:Bool) (T h n:Nat):C mir T 5 h 0 n=shiftConfig (ThresholdNative1365.code mir).q (C mir T 0 h 0 n):=by cases mir <;> rfl

theorem actual_halve (mir:Bool) (F:Bits) (T h n:Nat) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (halve mir)) F) (C mir T 0 h 0 n) (2*n+4)=
      orient (!mir) (cfg T 4 h 0 0 (countCell (n/2)) (countCell 0)):=by
  cases mir
  · exact halve_run F T n h hT hh
  · exact mirror_halve_run F T n h hT hh

/-- Conditional physical continuation consumes no register on a stop,
otherwise performs one real destructively mirrored pass. -/
theorem positive (mir:Bool) (F:Bits) (T h n i:Nat) (hn:2≤n) (hT:n+1≤T) (hh:h≤F.length+1)
    (hi:Inv .search (some (ThresholdNative1365.code mir)) F T i (C mir T 0 h 0 n)):
    iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) (2*n+8)=C (!mir) T 9 h 0 (n/2):=by
  rw [show 2*n+8=4+(2*n+4) by omega,iterate_add,threshold_link mir F T h n i (by omega) hh hi,if_pos hn,ready_eq]
  change iterate (step .search (some (branchCode (ThresholdNative1365.code mir) (halve mir) 0 5)) F)
    (shiftConfig (ThresholdNative1365.code mir).q (C mir T 0 h 0 n)) (2*n+4)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ThresholdNative1365.legal _) (halve_legal _) (ready_inv mir F T h n i hi),actual_halve mir F T h n hT hh]
  cases mir <;> rfl

theorem negative (mir:Bool) (F:Bits) (T h n i:Nat) (hn:n<2) (hT:2≤T) (hh:h≤F.length+1)
    (hi:Inv .search (some (ThresholdNative1365.code mir)) F T i (C mir T 0 h 0 n)):
    iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) 4=C mir T 10 h 0 n:=by
  rw [threshold_link mir F T h n i hT hh hi,if_neg (by omega)]

def control (mir:Bool) (F:Bits) (T h n:Nat):Bool:=
  if 2≤n then decide (iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) (2*n+8)=C (!mir) T 9 h 0 (n/2))
  else decide (iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) 4=C mir T 10 h 0 n)
example:control false [] 2 0 0=true:=by native_decide
example:control false [true] 2 1 1=true:=by native_decide
example:control false [false,true] 3 2 2=true:=by native_decide
example:control false [] 17 0 16=true:=by native_decide
example:control true [] 2 0 0=true:=by native_decide
example:control true [true] 2 1 1=true:=by native_decide
example:control true [false,true] 3 2 2=true:=by native_decide
example:control true [] 17 0 16=true:=by native_decide
#print axioms legal
#print axioms threshold_link
#print axioms positive
#print axioms negative
end ATG.PaperII.ThresholdLink1365
