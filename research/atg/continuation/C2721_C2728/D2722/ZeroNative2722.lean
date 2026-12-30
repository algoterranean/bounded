import DeadKey2722
namespace D2722
open ATG.BinaryPVCut D2562 D2626
open ATG.BinaryPVFormation
noncomputable section
set_option maxHeartbeats 3000000

theorem gate_old_bit (n g c x a j i : Nat) (ha : a≤j) (hj : j≤g.size)
    (hi : i<n.size+a) :
    bitAt (gateState n g c x j) i=bitAt (gateState n g c x a) i := by
  induction j with
  | zero =>
    have he : a=0 := by omega
    rw [he]
  | succ j ih =>
    by_cases he : a=j+1
    · subst a;rfl
    · rw [gate_wire_semantics n g c x j i (by omega) (by omega),
        if_neg (by omega)]
      exact ih (by omega) (by omega)

theorem literal_zero_output (n g c x : Nat) (hn : 0<n.size) (hg : 3≤g.size)
    (h00 : wireIndex (n.size+g.size).size c 0=0)
    (h01 : wireIndex (n.size+g.size).size c 1=0)
    (h10 : wireIndex (n.size+g.size).size c 2=0)
    (h11 : wireIndex (n.size+g.size).size c 3=n.size)
    (hl : wireIndex (n.size+g.size).size c (2*(g.size-1))=n.size+1)
    (hr : wireIndex (n.size+g.size).size c (2*(g.size-1)+1)=n.size+1) :
    output n g c x=0 := by
  have hb := gate_wire_semantics n g c x 0 n.size (by omega) (by omega)
  simp only [Nat.zero_add, Nat.add_zero, if_pos] at hb
  rw [h00,h01] at hb
  have hOld := gate_old_bit n g c x 0 1 0 (by omega) (by omega) (by omega)
  have hOne := gate_wire_semantics n g c x 1 (n.size+1) (by omega) (by omega)
  simp only [show 2*1=2 by decide,show 2*1+1=3 by decide,if_pos] at hOne
  rw [h10,h11] at hOne
  unfold D2626.nand at hb hOne
  have hbit := bitAt_le (gateState n g c x 0) 0
  have hTrue : bitAt (gateState n g c x 2) (n.size+1)=1 := by
    rw [hOne,hOld,hb]
    have h : bitAt (gateState n g c x 0) 0 = 0 ∨ bitAt (gateState n g c x 0) 0 = 1 := by omega
    rcases h with h|h <;> simp [h]
  have hh := gate_old_bit n g c x 2 (g.size-1) (n.size+1) (by omega) (by omega) (by omega)
  rw [hTrue] at hh
  have hEnd := gate_wire_semantics n g c x (g.size-1) (n.size+(g.size-1))
    (by omega) (by omega)
  rw [if_pos rfl,hl,hr,show g.size-1+1=g.size by omega] at hEnd
  unfold D2626.nand at hEnd
  rw [hh] at hEnd
  simp at hEnd
  unfold output
  rw [if_neg (by omega),show n.size+g.size-1=n.size+(g.size-1) by omega]
  exact hEnd

theorem deadCode_actual_output (n g x : Nat) (key : List Bool)
    (hn : 0<n.size) (hg : 3+key.length<g.size) :
    output n g (deadCode n.size g.size key) x=0 := by
  let N := n.size
  let G := g.size
  let rs := deadRows N G key
  have hc := deadRows_fieldcap N G key hg
  have hp := (D2634.packed_fields (N+G).size rs hc).2
  have hr := deadRows_length N G key hg.le
  have hl : rs.length=G := hr
  have h0 : rs[0]'(by omega)=(0,0) := rfl
  have h1 : rs[1]'(by omega)=(0,N) := rfl
  have hs : rs[G-1]'(by omega)=(N+1,N+1) := by
    change (deadRows N G key)[G-1]'(by omega)=_
    unfold deadRows D2706.template
    rw [List.getElem_append_right (by simp [D2706.constRows];omega)]
    rw [List.getElem_append_right (by simp [D2706.constRows];omega)]
    simp [deadSuffix]
  have p0 := hp 0 (by omega)
  have p1 := hp 1 (by omega)
  have pe := hp (G-1) (by omega)
  rw [h0] at p0
  rw [h1] at p1
  rw [hs] at pe
  apply literal_zero_output _ _ _ _ hn (by omega)
  · exact p0.1
  · exact p0.2
  · exact p1.1
  · exact p1.2
  · exact pe.1
  · exact pe.2

theorem deadCode_actual_prefix (t n g : Nat) (key : List Bool)
    (hn : 0<n.size) (hg : 3+key.length<g.size) :
    evalCode prefixCode ![t,n,g,deadCode n.size g.size key]=0 := by
  rw [prefix_exact]
  have h : ∀ j,tableState t n g (deadCode n.size g.size key) j=0 := by
    intro j
    induction j with
    | zero => rw [table_zero]
    | succ j ih =>
      rw [table_succ,ih,deadCode_actual_output n g j key hn hg]
      simp
  exact h _

theorem deadCode_bound (n g : Nat) (key : List Bool)
    (hg : 3+key.length<g.size) :
    deadCode n.size g.size key < codeCap n g := by
  have h := (D2634.packed_fields (n.size+g.size).size
    (deadRows n.size g.size key) (deadRows_fieldcap n.size g.size key hg)).1
  rw [deadRows_length n.size g.size key hg.le] at h
  unfold deadCode codeCap codeBits
  convert h using 1 <;> ac_rfl

theorem actual_first_reply (t n g : Nat) (key : List Bool)
    (hn : 0<n.size) (hg : 3+key.length<g.size) :
    ∃ c : Fin (codeCap n g),
      (actualMap t n g c).val=0 ∧
      D2706.decode n.size (n.size+g.size).size c.val key.length=key := by
  refine ⟨⟨deadCode n.size g.size key,deadCode_bound n g key hg⟩,?_,?_⟩
  · exact deadCode_actual_prefix t n g key hn hg
  · exact deadKey_decode_total n.size g.size key hg

#print axioms actual_first_reply
#print axioms deadCode_actual_prefix
#print axioms deadCode_bound
#print axioms deadCode_actual_output
#print axioms gate_old_bit
#print axioms literal_zero_output
end
end D2722
