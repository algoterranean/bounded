import PaperIILoader
namespace ROOT1311
open PaperI PaperI.Native

theorem hot_last (t : Nat) : oneHot (t+1) t = List.replicate t false ++ [true] := by
  unfold oneHot
  rw [List.range_succ,List.map_append]
  have h : (List.range t).map (fun j => decide (j=t))=List.replicate t false := by
    apply List.ext_get
    · simp
    · intro i hi hj
      simp only [List.length_map,List.length_range] at hi
      simp [show i≠t by omega]
  rw [h]
  simp

theorem clock_flat (t : Nat) (W : List Bits) :
    (listCodec (bitsCodec (t+1)) W.length).encode W = W.flatten := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    change (bitsCodec (t+1)).encode w ++ (listCodec (bitsCodec (t+1)) W.length).encode W = w ++ W.flatten
    rw [ih]; rfl

def rowsBefore (b t d : Nat) : List Bits :=
  (List.range d).map fun i => oneHot (t+1) (capped b t i)
def rowsFull (b t d : Nat) : List Bits :=
  (List.range (d+1)).map fun i => oneHot (t+1) (capped b t i)

def genuineClock (b t d : Nat) : Bits := packClock t d (rowsFull b t d)

theorem rows_last (b t d : Nat) (hb : 1≤b) (ht : 1≤t) (hc : t≤b^d) :
    rowsFull b t d = rowsBefore b t d ++ [oneHot (t+1) t] := by
  unfold rowsFull rowsBefore
  rw [List.range_succ,List.map_append]
  have hcap : capped b t d=t := (capped_clock_iff b t d hb ht).mpr hc
  simp [hcap]

theorem genuine_suffix (b t d : Nat) (hb : 1≤b) (ht : 1≤t) (hc : t≤b^d)
    (k : Nat) (hk : k≤t) :
    (genuineClock b t d).reverse.take (k+2) = [true,true] ++ List.replicate k false := by
  have hlen : (rowsFull b t d).length=d+1 := by simp [rowsFull]
  unfold genuineClock packClock clockCodec
  rw [←hlen,clock_flat,rows_last b t d hb ht hc,List.flatten_append,hot_last]
  simp [mark,List.reverse_append,List.append_assoc,List.take_append,
    List.take_replicate,Nat.min_eq_left hk,Nat.sub_eq_zero_of_le hk]

#print axioms hot_last
#print axioms clock_flat
#print axioms rows_last
#print axioms genuine_suffix
end ROOT1311
