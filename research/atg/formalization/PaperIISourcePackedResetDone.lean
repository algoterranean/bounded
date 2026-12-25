import PaperIISourcePackedReset
/-! Actual reverse clearing to the preserved physical origin sentinel.
Both header and datum are physically cleared; no use of an external
visited-length test. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourcePackedResetDone
open PaperI.Native ATG.PaperII.FairProducer ATG.PaperII.SourceSearchTwin
open ATG.PaperII.SourcePackedCells ATG.PaperII.SourcePackedCleanupCells
open ATG.PaperII.SourcePackedWhole ATG.PaperII.SourcePackedReset
abbrev Bits := PaperI.Native.Bits

theorem erase_one (b:Bool) (x:Bits) (T m i k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (ht:2*m+1≤T) (hm:0<m)
    (hf:∀ l,f l<3) (hb:B.getD k 0<3) (hB:k<B.length) :
    iterate (tick b x) (cfgR b 4 i (2*m+1) k (packed T m f) B o) 2=
      cfgR b 4 i (2*(m-1)+1) k (packed T (m-1) (upd f m 0)) B o := by
  change tick b x (tick b x (cfgR b 4 i (2*m+1) k (packed T m f) B o))=_
  rw [stepR b x 4 i (2*m+1) k _ B o (by decide) hi (packed_good _ _ _ hf _) hb hB]
  change tick b x (cfgR b 5 i (2*m) k ((packed T m f).set (2*m+1) 0) B o)=_
  rw [store T m m 0 f ht]
  have hg:=upd_lt f m 0 hf (by decide)
  rw [stepR b x 5 i (2*m) k _ B o (by decide) hi (packed_good _ _ _ hg _) hb hB,
    packed_header T m m (upd f m 0) (by omega)]
  have he:SourcePackedCells.header m m=1:=by simp [SourcePackedCells.header,show m≠0 by omega]
  rw [he]
  change cfgR b 4 i (moveHead (2*m) 0) k ((packed T m (upd f m 0)).set (2*m) 0) B o=_
  rw [←store T m m 0 f ht,delete_frontier T m f ht hm]
  congr 1
  unfold moveHead
  omega

theorem erase_origin (b:Bool) (x:Bits) (T i k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (ht:1≤T) (hf:∀ l,f l<3) (hs:supported 0 f)
    (hb:B.getD k 0<3) (hB:k<B.length) :
    iterate (tick b x) (cfgR b 4 i 1 k (packed T 0 f) B o) 2=
      cfgR b 6 i 0 k (packed T 0 (fun _=>0)) B o := by
  change tick b x (tick b x (cfgR b 4 i 1 k (packed T 0 f) B o))=_
  rw [stepR b x 4 i 1 k _ B o (by decide) hi (packed_good _ _ _ hf _) hb hB]
  change tick b x (cfgR b 5 i 0 k ((packed T 0 f).set 1 0) B o)=_
  rw [clear_origin T f ht hs]
  rw [stepR b x 5 i 0 k _ B o (by decide) hi (packed_good _ _ _ (fun _=>by decide) _) hb hB]
  have he:(packed T 0 (fun _=>0)).getD 0 0=2:=by
    simpa [SourcePackedCells.header] using packed_header T 0 0 (fun _=>0) (by omega)
  rw [he]
  change cfgR b 6 i 0 k ((packed T 0 (fun _=>0)).set 0 2) B o=_
  rw [←he,preserve T 0 0 _ (by omega)]

theorem erase_all (b:Bool) (x:Bits) (T m i k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (ht:2*m+1≤T) (hf:∀ l,f l<3) (hs:supported m f)
    (hb:B.getD k 0<3) (hB:k<B.length) :
    iterate (tick b x) (cfgR b 4 i (2*m+1) k (packed T m f) B o) (2*(m+1))=
      cfgR b 6 i 0 k (packed T 0 (fun _=>0)) B o := by
  induction m generalizing f with
  | zero=>exact erase_origin b x T i k f B o hi ht hf hs hb hB
  | succ m ih=>
    rw [show 2*(m+1+1)=2+2*(m+1) by omega,iter_add,
      erase_one b x T (m+1) i k f B o hi ht (by omega) hf hb hB,Nat.add_sub_cancel]
    exact ih _ (by omega) (upd_lt f _ 0 hf (by decide)) (supported_delete _ _ hs (by omega)) 

def resetTime (h m : Nat) := 2*h+1+2*(m+1)+1+2*(m+1)

theorem reset_complete (b:Bool) (x:Bits) (T m i h k:Nat) (f:Nat→Nat) (B:List Nat) (o:Bits)
    (hi:i≤x.length+1) (hh:2*h≤T) (ht:2*(m+1)≤T)
    (hf:∀ l,f l<3) (hs:supported m f) (hb:B.getD k 0<3) (hB:k<B.length) :
    iterate (tick b x) (cfgR b 0 i (2*h) k (packed T m f) B o) (resetTime h m)=
      cfgR b 6 i 0 k (packed T 0 (fun _=>0)) B o := by
  unfold resetTime
  rw [iter_add,iter_add,iter_add,iter_add,rewind_all b x T m i h k f B o hi hh hf hb hB]
  simp only [iterate]
  rw [turn_origin b x T m i k f B o hi hf hb hB]
  rw [scan_all b x T m i (m+1) k f B o hi ht (by omega) hf hb hB]
  rw [turn_right b x T m i k f B o hi ht hf hb hB]
  exact erase_all b x T m i k f B o hi (by omega) hf hs hb hB

theorem reset_bound (h m t:Nat) (hh:h≤t) (hm:m≤t) :
    resetTime h m≤6*t+6 := by unfold resetTime;omega

#print axioms erase_one
#print axioms erase_origin
#print axioms erase_all
#print axioms reset_complete
#print axioms reset_bound
end ATG.PaperII.SourcePackedResetDone
