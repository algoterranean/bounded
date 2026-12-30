import TreePC2827
namespace Z2827
open ATG.PaperII Z2819

def Tree.cost : Tree→Nat
| .leaf p z=>p.length+z.length+3
| .split i l r=>i+4+l.cost+r.cost

theorem tree_wire_leaf (p z:Word):
    (encodeTree (.leaf p z)).length=2*(p.length+z.length)+6:=by
  simp [encodeTree,ConePack.encode_exact]
theorem tree_wire_split (i:Nat)(l r:Tree):
    (encodeTree (.split i l r)).length=2*(i+(encodeTree l).length+(encodeTree r).length)+8:=by
  simp [encodeTree,ConePack.encode_exact];omega

theorem tree_cost_lower (t:Tree):t.cost≤(encodeTree t).length:=by
  induction t with
  | leaf p z=>rw [tree_wire_leaf];simp [Tree.cost];omega
  | split i l r ihl ihr=>rw [tree_wire_split];simp [Tree.cost];omega

theorem tree_wire_upper (t:Tree)(k:Nat)(h:t.depth≤k):
    (encodeTree t).length≤2^(k+1)*t.cost:=by
  induction t generalizing k with
  | leaf p z=>
    rw [tree_wire_leaf]
    simp only [Tree.cost]
    have hh:2≤2^(k+1):=by rw [Nat.pow_succ];have :=Nat.one_le_pow k 2 (by decide);omega
    calc
      _ = 2*(p.length+z.length+3):=by omega
      _ ≤ 2^(k+1)*(p.length+z.length+3):=Nat.mul_le_mul_right _ hh
  | split i l r ihl ihr=>
    cases k with
    | zero=>simp [Tree.depth] at h
    | succ k=>
      have hl:l.depth≤k:=by simp [Tree.depth] at h;omega
      have hr:r.depth≤k:=by simp [Tree.depth] at h;omega
      rw [tree_wire_split]
      simp only [Tree.cost]
      have h2:2≤2^(k+1):=by rw [Nat.pow_succ];have :=Nat.one_le_pow k 2 (by decide);omega
      calc
        2*(i+(encodeTree l).length+(encodeTree r).length)+8
            ≤ 2*(i+4+2^(k+1)*l.cost+2^(k+1)*r.cost):=by
              have hL:=ihl k hl
              have hR:=ihr k hr
              omega
        _ ≤ 2*(2^(k+1)*(i+4)+2^(k+1)*l.cost+2^(k+1)*r.cost):=by
            have hI:1*(i+4)≤2^(k+1)*(i+4):=Nat.mul_le_mul_right _ (by omega)
            omega
        _ = 2^(k+1+1)*(i+4+l.cost+r.cost):=by
          rw [Nat.pow_succ]
          ring

theorem tree_leaves (prime:Word→Bool)(C:FieldChecker)(bound k:Nat)(f:CNF)(w:Word)
    (h:checkTree prime C bound k f w=true):
    ∃ t:Tree,encodeTree t=w∧t.depth≤k∧semanticTree prime C bound f t=true:=by
  induction k generalizing f w with
  | zero=>
    cases w with
    | nil=>simp [checkTree] at h
    | cons b w=>cases b with
      | false=>simp [checkTree] at h
      | true=>
        simp only [checkTree] at h
        split at h
        · rename_i p z he
          exact ⟨.leaf p z,by rw [encodeTree,ConePack.decode_sound _ _ he],by simp [Tree.depth],h⟩
        · contradiction
  | succ k ih=>
    cases w with
    | nil=>simp [checkTree] at h
    | cons b w=>cases b with
      | true=>
        simp only [checkTree] at h
        split at h
        · rename_i p z he
          exact ⟨.leaf p z,by rw [encodeTree,ConePack.decode_sound _ _ he],by simp [Tree.depth],h⟩
        · contradiction
      | false=>
        simp only [checkTree] at h
        split at h
        · rename_i ix l r he
          simp only [Bool.and_eq_true] at h
          obtain ⟨tl,hl,hld,hls⟩:=ih _ _ h.1.2
          obtain ⟨tr,hr,hrd,hrs⟩:=ih _ _ h.2
          have hi:List.replicate ix.length true=ix:=by
            apply List.ext_getElem
            · simp
            · intro j hj hk
              simp only [List.getElem_replicate]
              have :=List.all_eq_true.mp h.1.1.1 _ (List.getElem_mem hk)
              simpa using this.symm
          refine ⟨.split ix.length tl tr,?_,?_,?_⟩
          · rw [encodeTree,hi,hl,hr,ConePack.decode_sound _ _ he]
          · simp [Tree.depth];omega
          · simp [semanticTree,h.1.1.2,hls,hrs]
        · contradiction

theorem checkTree_monotone (prime:Word→Bool)(C:FieldChecker)(bound k j:Nat)(f:CNF)(w:Word)
    (hk:k≤j)(h:checkTree prime C bound k f w=true):
    checkTree prime C bound j f w=true:=by
  obtain ⟨t,ht,hd,hsem⟩:=tree_leaves prime C bound k f w h
  rw [←ht,tree_encoding_exact prime C bound j f t (Nat.le_trans hd hk)]
  exact hsem

theorem checker_monotone (prime:Word→Bool)(C:FieldChecker)(k j:Nat)(F w:Word)
    (hk:k≤j)(h:checker prime C k F w=true):
    checker prime C j F w=true:=by
  unfold checker at h ⊢
  split at h
  · rename_i f he
    exact checkTree_monotone _ _ _ _ _ _ _ hk h
  · contradiction
#print axioms tree_wire_leaf
#print axioms tree_wire_split
#print axioms tree_cost_lower
#print axioms tree_wire_upper
#print axioms tree_leaves
#print axioms checker_monotone
end Z2827
