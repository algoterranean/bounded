import HeaderCursorLink
import SuffixReader
/-! Strict actual live-prefix bridge for the counted cursor cycle and
its true-origin raw-header wrapper. -/
namespace ATG.PaperII.CursorLive1397
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.CyclicHalve1374 (start time offset dest relocate)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.ThresholdNative1365 (C)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (branch_chain suffix_iteration)
set_option linter.unusedSimpArgs false

theorem local_live (mir:Bool) (F:Bits) (T h n j:Nat) (o:Bits) (hh:h≤F.length+1)
    (hl:∀ a≤j,(iterate (step .search (some (ThresholdLink1365.code mir)) F) (C mir T 0 h 0 n) a).state<9):
    (iterate (step .search (some CountedCycle1381.code) F) (out (start mir T h n) o) j).state<18:=by
  unfold start
  rw [CountedCycle1381.iter_local mir F _ o T 0 _ (PassLive1374.pass_ready mir F T h n 0 hh)
    (by rw [ThresholdNative1365.state_of];decide) (fun k hk=>hl k (by omega))]
  change dest mir (iterate _ _ j).state<18
  rw [CyclicHalve1374.dest_live _ _ (hl j (Nat.le_refl _))]
  have hj:=hl j (Nat.le_refl _)
  cases mir <;> simp [offset] <;> omega

theorem counted_live (mir:Bool) (F:Bits) (T h n j:Nat) (o:Bits) (hT:n+1≤T) (hT2:2≤T) (hh:h≤F.length+1) (hj:j<time n):
    (iterate (step .search (some CountedCycle1381.code) F) (out (start mir T h n) o) j).state<18:=by
  induction n using Nat.strongRecOn generalizing mir j o with
  | ind n ih=>
    rw [CyclicHalve1374.time] at hj
    by_cases hn:2≤n
    · simp only [dif_pos hn] at hj
      by_cases hp:j<2*n+8
      · exact local_live mir F T h n j o hh (fun a ha=>PassLive1374.positive_live mir F T h n a hn hT hh (by omega))
      · let k:=j-(2*n+8)
        have hk:k<time (n/2):=by dsimp [k];omega
        rw [show j=2*n+8+k by dsimp [k];omega,iterate_add,CountedCycle1381.positive mir F T h n o hn hT hh]
        exact ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (!mir) k (o++[true]) (by omega) hk
    · simp only [dif_neg hn] at hj
      exact local_live mir F T h n j o hh (fun a ha=>PassLive1374.threshold_live mir F T h n a hT2 hh (by omega))

theorem cursor_live (D:Bits) (q T j:Nat) (hT:q+2≤T) (hj:j<time (q+1)):
    (iterate (step .search (some CursorCycle1389.code) (widthHeader q++D)) (start false T (q+2) (q+1)) j).state<18:=by
  let F:=widthHeader q++D
  let c:=start false T (q+2) (q+1)
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  have hOld:Inv .search (some CountedCycle1381.code) F T (OriginalHeader1357.loadTime q) c:=by
    obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=HeaderCursorLink1389.ready_inv D q T (by omega)
    exact ⟨by change 0≤19;decide,h1,h2,h3,h4,h5,h6⟩
  change (iterate (step .search (some CursorCycle1389.code) F) (CursorCycle1389.staged c) j).state<18
  rw [CursorCycle1389.iter_map F c T (OriginalHeader1357.loadTime q) j hOld]
  exact counted_live false F T (q+2) (q+1) j [] hT (by omega) hh hj

theorem prefix_live (D:Bits) (q T j:Nat) (hT:q+2≤T) (hj:j<OriginalHeader1357.loadTime q):
    (iterate (step .search (some HeaderCursorLink1389.code) (widthHeader q++D)) (initial .search (some HeaderCursorLink1389.code) T) j).state<21:=by
  let A:=OriginalHeader1357.code
  let B:=CursorCycle1389.code
  let F:=widthHeader q++D
  let t:=OriginalHeader1357.loadTime q
  let c:=initial .search (some A) T
  have hi:Inv .search (some A) F T 0 c:=initial_inv _ _ _ _
  have hl:∀ k<t,((makeChain (step .search (some A) F) c t).getD k c).state<A.q:=by
    intro k hk
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain]
    exact OriginalHeader1357.loader_live D q T k (by omega) hk
  have hz:c.state<A.q:=OriginalHeader1357.loader_live D q T 0 (by omega) (by unfold OriginalHeader1357.loadTime;omega)
  have hc:=branch_chain A B F c 0 19 T 0 t OriginalHeader1357.code_legal hi hl hz
  have hlen:j<(makeChain (step .search (some A) F) c t).length:=by simp [makeChain_length];omega
  have he:(makeChain (step .search (some (branchCode A B 0 19)) F) c t).getD j c=
      branchCfg A.q (A.q+0) (A.q+19) ((makeChain (step .search (some A) F) c t).getD j c):=by
    rw [hc,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlen]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen]
  rw [branch_live_id A.q _ _ _ (hl j hj)] at he
  rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain,makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain] at he
  change (iterate (step .search (some (branchCode A B 0 19)) F) c j).state<21
  rw [he]
  have hs:=OriginalHeader1357.loader_live D q T j (by omega) hj
  change (iterate (step .search (some A) F) c j).state<3 at hs
  omega

theorem live (D:Bits) (q T j:Nat) (hT:q+2≤T) (hj:j<HeaderCursorLink1389.elapsed q):
    (iterate (step .search (some HeaderCursorLink1389.code) (widthHeader q++D)) (initial .search (some HeaderCursorLink1389.code) T) j).state<21:=by
  by_cases h:j<OriginalHeader1357.loadTime q
  · exact prefix_live D q T j hT h
  · let k:=j-OriginalHeader1357.loadTime q
    have hk:k<time (q+1):=by dsimp [k,HeaderCursorLink1389.elapsed] at *;omega
    rw [show j=OriginalHeader1357.loadTime q+k by dsimp [k];omega,iterate_add,HeaderCursorLink1389.linked_prefix D q T (by omega)]
    change (iterate (step .search (some (branchCode OriginalHeader1357.code CursorCycle1389.code 0 19)) (widthHeader q++D))
      (shiftConfig OriginalHeader1357.code.q (start false T (q+2) (q+1))) k).state<21
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ OriginalHeader1357.code_legal CursorCycle1389.legal (HeaderCursorLink1389.ready_inv D q T (by omega))]
    have hs:=cursor_live D q T k hT hk
    change 3+(iterate (step .search (some CursorCycle1389.code) (widthHeader q++D)) (start false T (q+2) (q+1)) k).state<21
    omega

#print axioms counted_live
#print axioms cursor_live
#print axioms live
end ATG.PaperII.CursorLive1397
