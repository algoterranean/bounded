import OrientationDispatch
/-! Strict earlier-live property for the readable work register stage. -/
namespace ATG.PaperII.ReaderLive1397
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.SuffixReader1389 (C F)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader)

theorem state_of (mir:Bool) (T s h p k:Nat) (o:Bits):(C mir T s h p k o).state=s:=by cases mir <;> rfl

theorem live (mir:Bool) (P D:Bits) (m T j:Nat) (o:Bits) (hT:m+1≤T) (hj:j<2*m+3):
    (iterate (step .search (some (SuffixReader1389.code mir)) (F P D m)) (C mir T 0 (P.length+1) 0 0 o) j).state<3:=by
  have h0:iterate (step .search (some (SuffixReader1389.code mir)) (F P D m)) (C mir T 0 (P.length+1) 0 0 o) 1=C mir T 1 (P.length+1) 1 0 o:=SuffixReader1389.start mir P D m T o
  have h2:iterate (step .search (some (SuffixReader1389.code mir)) (F P D m)) (C mir T 1 (P.length+m+1) (m+1) m o) 1=C mir T 2 (P.length+m+2) m (m+1) o:=SuffixReader1389.delimiter mir P D m T o hT
  by_cases hz:j=0
  · subst j;rw [iterate,state_of];decide
  · by_cases hp:j≤m+1
    · rw [show j=1+(j-1) by omega,iterate_add,h0,SuffixReader1389.load_all mir P D m (j-1) T o (by omega) hT,state_of]
      decide
    · let k:=j-(1+m+1)
      have hk:k≤m:=by dsimp [k];omega
      rw [show j=(1+m+1)+k by dsimp [k];omega,iterate_add,iterate_add,iterate_add,h0,SuffixReader1389.load_all mir P D m m T o (Nat.le_refl _) hT,h2,SuffixReader1389.rewind_all mir P D m m k T o (Nat.le_refl _) hk hT,state_of]
      decide

theorem raw_live (mir:Bool) (D:Bits) (q T j:Nat) (o:Bits) (hT:width q≤T) (hj:j<2*(width q-1)+3):
    (iterate (step .search (some (SuffixReader1389.code mir)) (widthHeader q++D)) (C mir T 0 (q+2-width q) 0 0 o) j).state<3:=by
  let m:=width q-1
  let P:=List.replicate (q+1-width q) true
  have hw:=SuffixReader1389.width_le q
  have hp:=SuffixReader1389.width_pos q
  have hlen:P.length=q+1-width q:=by simp [P]
  have h0:P.length+1=q+2-width q:=by omega
  have h2:m+1=width q:=by dsimp [m];omega
  have h3:F P D m=widthHeader q++D:=by
    have hsum:q+1-width q+m=q:=by dsimp [m];omega
    change List.replicate (q+1-width q) true++(List.replicate m true++[false])++D=(List.replicate q true++[false])++D
    rw [←List.append_assoc (List.replicate (q+1-width q) true) (List.replicate m true) [false],List.replicate_append_replicate,hsum]
  have hl:=live mir P D m T j o (by omega) hj
  rw [h0,h3] at hl
  exact hl
#print axioms raw_live
end ATG.PaperII.ReaderLive1397
