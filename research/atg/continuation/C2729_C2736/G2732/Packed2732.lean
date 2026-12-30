import Restriction2732
import Packing2634
namespace ATG.G2732.Packed
open ATG.G2732

theorem rows_length (N N' z j:Nat)(inp:Nat→Nat)(rs:List Row):
    (rowsFrom N N' z inp j rs).length=rs.length:=by
  induction rs generalizing j with
  | nil=>rfl
  | cons r rs ih=>cases r;simp [rowsFrom,ih]

theorem fields_bound (N N' z j w:Nat)(inp:Nat→Nat)(rs:List Row)
    (hb:N'+j+rs.length≤2^w)(hz:z<N')(hr:∀ p<N,inp p<N'):
    ∀ p∈ D2634.flattenRows (rowsFrom N N' z inp j rs),p<2^w :=by
  induction rs generalizing j with
  | nil=>simp [rowsFrom,D2634.flattenRows]
  | cons r rs ih=>
    cases r with
    | mk a b=>
      intro p hp
      simp only [rowsFrom,D2634.flattenRows,List.mem_cons] at hp
      have ha:=parent_legal N N' j z inp hz hr a
      have hb':=parent_legal N N' j z inp hz hr b
      rcases hp with rfl|rfl|hp
      · simp at hb;omega
      · simp at hb;omega
      · exact ih (j+1) (by simp at hb;omega) p hp

theorem native_fields (N N' z j w:Nat)(inp:Nat→Nat)(rs:List Row)
    (hb:N'+j+rs.length≤2^w)(hz:z<N')(hr:∀ p<N,inp p<N'):
    let rr:=rowsFrom N N' z inp j rs
    let c:=D2634.packed w rr
    c<2^(w*(2*rs.length)) ∧ ∀ i (hi:i<rr.length),
      D2634.wireIndex w c (2*i)=rr[i].1 ∧ D2634.wireIndex w c (2*i+1)=rr[i].2 := by
  dsimp only
  have h:=D2634.packed_fields w (rowsFrom N N' z inp j rs) (fields_bound _ _ _ _ _ _ _ hb hz hr)
  have hl:=rows_length N N' z j inp rs
  constructor
  · rw [←hl];exact h.1
  · exact h.2

#print axioms rows_length
#print axioms fields_bound
#print axioms native_fields
end ATG.G2732.Packed
