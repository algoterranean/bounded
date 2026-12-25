import PaperIISourceSearchTwin
import PaperIIKeyMove
/-! Two physical cells per virtual work cell: even header 2 at
origin, contiguous allocated range header 1, then unallocated 0;
odd data cell is the full native trit. The physical origin is thus
detectable even if virtual data are arbitrary. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace ATG.PaperII.SourcePackedCells
open PaperI.Native ATG.PaperII.KeyMove
abbrev Bits := PaperI.Native.Bits

def header (m j : Nat) := if j=0 then 2 else if j≤m then 1 else 0
def packedCell (m : Nat) (f : Nat→Nat) (i : Nat) :=
  if i%2=0 then header m (i/2) else f (i/2)
def packed (T m : Nat) (f : Nat→Nat) := tab T (packedCell m f)
def upd (f : Nat→Nat) (j v i : Nat) := if i=j then v else f i

theorem header_lt (m j : Nat) : header m j<3 := by
  unfold header
  split
  · decide
  · split<;>decide

theorem cell_lt (m : Nat) (f : Nat→Nat) (i : Nat) (hf:∀ j,f j<3) :
    packedCell m f i<3 := by unfold packedCell;split;exact header_lt _ _;exact hf _

theorem packed_header (T m h : Nat) (f : Nat→Nat) (hh:2*h≤T) :
    (packed T m f).getD (2*h) 0=header m h := by
  rw [packed,tab_get _ _ _ hh]
  simp [packedCell,Nat.mul_comm 2 h]

theorem packed_data (T m h : Nat) (f : Nat→Nat) (hh:2*h+1≤T) :
    (packed T m f).getD (2*h+1) 0=f h := by
  rw [packed,tab_get _ _ _ hh]
  have he:(2*h+1)/2=h:=by omega
  have hm:(2*h+1)%2≠0:=by omega
  simp [packedCell,he,hm]

theorem allocate (T m h : Nat) (f : Nat→Nat) (hh:2*h≤T) (hm:h≤m+1) :
    (packed T m f).set (2*h) (if h=0 then 2 else 1)=packed T (max m h) f := by
  unfold packed
  rw [tab_set _ _ _ _ hh]
  congr 1
  funext i
  by_cases he:i=2*h
  · subst i
    simp [packedCell,Nat.mul_comm 2 h,header]
  · rw [if_neg he]
    unfold packedCell
    by_cases hi:i%2=0
    · simp only [hi,if_true]
      have hj:i/2≠h:=by omega
      by_cases hz:i/2=0
      · simp [header,hz]
      · have hc:(i/2≤m)↔(i/2≤max m h):=by omega
        simp only [header,hz,if_false,hc]
    · simp [hi]

theorem store (T m h v : Nat) (f : Nat→Nat) (hh:2*h+1≤T) :
    (packed T m f).set (2*h+1) v=packed T m (upd f h v) := by
  unfold packed
  rw [tab_set _ _ _ _ hh]
  congr 1
  funext i
  by_cases he:i=2*h+1
  · subst i
    have ha:(2*h+1)/2=h:=by omega
    have hb:(2*h+1)%2≠0:=by omega
    simp [packedCell,ha,hb,upd]
  · rw [if_neg he]
    unfold packedCell upd
    by_cases hi:i%2=0
    · simp [hi]
    · have hh':i/2≠h:=by omega
      simp [hi,hh']

theorem preserve (T m i : Nat) (f : Nat→Nat) (hi:i≤T) :
    (packed T m f).set i ((packed T m f).getD i 0)=packed T m f := by
  unfold packed
  rw [tab_get _ _ _ hi,tab_same _ _ _ hi]

theorem packed_good (T m : Nat) (f : Nat→Nat) (hf:∀ j,f j<3) (i : Nat) :
    (packed T m f).getD i 0<3 := by
  by_cases hi:i≤T
  · rw [packed,tab_get _ _ _ hi]
    exact cell_lt _ _ _ hf
  · simp [packed,tab,List.getD_eq_getElem?_getD,show ¬i<T+1 by omega]

theorem blank_origin (T : Nat) :
    (List.replicate (T+1) 0).set 0 2=packed T 0 (fun _=>0) := by
  rw [←blank_tab,tab_set _ _ _ _ (by omega)]
  unfold packed
  congr 1
  funext i
  by_cases hi:i=0
  · subst i; rfl
  · simp [hi,packedCell,header]
    by_cases h:i%2=0
    · have hh:i/2≠0:=by omega
      simp [h,show ¬i<2 by omega]
    · simp [h]

theorem upd_lt (f : Nat→Nat) (j v : Nat) (hf:∀ i,f i<3) (hv:v<3) :
    ∀ i,upd f j v i<3 := by intro i;unfold upd;split;exact hv;exact hf i

#print axioms header_lt
#print axioms cell_lt
#print axioms packed_header
#print axioms packed_data
#print axioms allocate
#print axioms store
#print axioms preserve
#print axioms packed_good
#print axioms blank_origin
#print axioms upd_lt
end ATG.PaperII.SourcePackedCells
