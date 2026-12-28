import ThresholdLink
/-! Strict live-prefix and concrete invariant of the physically joined
threshold+one-halving passes. These are the prerequisites for redirecting
both terminal labels of either pass into a fixed alternating driver. -/
namespace ATG.PaperII.PassLive1374
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (branch_chain suffix_iteration)
open ATG.PaperII.ThresholdNative1365 (C orient)
open ATG.PaperII.ThresholdLink1365 (halve)
open ATG.PaperII.UnaryHalve1349 (cfg)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.StatusStrip1308 (tab iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)
set_option linter.unusedSimpArgs false

theorem marked_member (T n:Nat) (a:Nat) (ha:a∈tab T (countCell n)):a<3:=by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
  exact count_lt _ _

theorem ready (mir:Bool) (F:Bits) (T h n i:Nat) (hh:h≤F.length+1):
    Inv .search (some (ThresholdNative1365.code mir)) F T i (C mir T 0 h 0 n):=by
  cases mir <;>
    simp [PaperI.Native.Inv,C,orient,cfg,UnaryHalve1349.flipCfg,ThresholdNative1365.code,codeQ,tapes,tab,marked_member] <;>
    exact ⟨hh,fun a ha=>count_lt _ _,fun a ha=>count_lt _ _⟩

theorem pass_ready (mir:Bool) (F:Bits) (T h n i:Nat) (hh:h≤F.length+1):
    Inv .search (some (ThresholdLink1365.code mir)) F T i (C mir T 0 h 0 n):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ready mir F T h n i hh
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  rw [ThresholdNative1365.state_of];exact Nat.zero_le _

theorem threshold_live (mir:Bool) (F:Bits) (T h n j:Nat) (hT:2≤T) (hh:h≤F.length+1) (hj:j<4):
    (iterate (step .search (some (ThresholdLink1365.code mir)) F) (C mir T 0 h 0 n) j).state<9:=by
  let A:=ThresholdNative1365.code mir
  let B:=halve mir
  let c:=C mir T 0 h 0 n
  have hl:∀ k<4,((makeChain (step .search (some A) F) c 4).getD k c).state<A.q:=by
    intro k hk
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain]
    exact ThresholdNative1365.live mir F T h n k hT hh hk
  have hz:c.state<A.q:=by rw [show c=C mir T 0 h 0 n by rfl,ThresholdNative1365.state_of];change 0<5;decide
  have hc:=branch_chain A B F c 0 5 T 0 4 (ThresholdNative1365.legal _) (ready mir F T h n 0 hh) hl hz
  have hlen:j<(makeChain (step .search (some A) F) c 4).length:=by simp [makeChain_length];omega
  have he:(makeChain (step .search (some (branchCode A B 0 5)) F) c 4).getD j c=
      branchCfg A.q (A.q+0) (A.q+5) ((makeChain (step .search (some A) F) c 4).getD j c):=by
    rw [hc,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlen]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen]
  rw [branch_live_id A.q _ _ _ (hl j hj)] at he
  rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain,makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain] at he
  change (iterate (step .search (some (branchCode A B 0 5)) F) c j).state<9
  rw [he]
  have hs:=ThresholdNative1365.live mir F T h n j hT hh hj
  change (iterate (step .search (some A) F) c j).state<5 at hs
  omega

theorem half_live (mir:Bool) (F:Bits) (T h n k:Nat) (hT:n+1≤T) (hh:h≤F.length+1) (hk:k<2*n+4):
    (iterate (step .search (some (halve mir)) F) (C mir T 0 h 0 n) k).state<4:=by
  cases mir
  · exact UnaryHalve1349.halve_live F T n h k hT hh hk
  · exact UnaryHalve1349.mirror_halve_live F T n h k hT hh hk

theorem positive_live (mir:Bool) (F:Bits) (T h n j:Nat) (hn:2≤n) (hT:n+1≤T) (hh:h≤F.length+1) (hj:j<2*n+8):
    (iterate (step .search (some (ThresholdLink1365.code mir)) F) (C mir T 0 h 0 n) j).state<9:=by
  by_cases hj4:j<4
  · exact threshold_live mir F T h n j (by omega) hh hj4
  · let k:=j-4
    have hk:k<2*n+4:=by dsimp [k];omega
    rw [show j=4+k by dsimp [k];omega,iterate_add,ThresholdLink1365.threshold_link mir F T h n 0 (by omega) hh (ready mir F T h n 0 hh),if_pos hn,ThresholdLink1365.ready_eq]
    change (iterate (step .search (some (branchCode (ThresholdNative1365.code mir) (halve mir) 0 5)) F)
      (shiftConfig (ThresholdNative1365.code mir).q (C mir T 0 h 0 n)) k).state<9
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ThresholdNative1365.legal _) (ThresholdLink1365.halve_legal _) (ThresholdLink1365.ready_inv mir F T h n 0 (ready mir F T h n 0 hh))]
    have hs:=half_live mir F T h n k hT hh hk
    change 5+(iterate (step .search (some (halve mir)) F) (C mir T 0 h 0 n) k).state<9
    omega

#print axioms ready
#print axioms threshold_live
#print axioms positive_live
end ATG.PaperII.PassLive1374
