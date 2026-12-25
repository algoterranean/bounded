import PaperIMFVNumericWalk

/-! Every actual leaf of the residue tree, including invalid slots, is
identified by its indexed numeric walk. At full depth only one literal
input bit is tested; no prefix sum occurs in the source leaf. -/
namespace PaperI.MFV
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1800000

def residueLeafTest (q : Nat) (X : Bits) (j h l k v : Nat) : Prop :=
  legalWalk q v h ∧ prefixBit X j (l+walkIndex v h)%q=walkResidue q v h k

theorem residueLeaf_exact (q : Nat) (X : Bits) (j h l k : Nat) (p : List Bool)
    (hp:p.length=3*h) :
    nodeValue (residueTree q X j h l k) p=true↔residueLeafTest q X j h l k (heapAddr p) := by
  induction h generalizing l k p with
  | zero=>
    have hnil:p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [residueTree,nodeValue,descend,treeValue,residueLeafTest,legalWalk,walkIndex,walkResidue]
  | succ h ih=>
    cases p with
    | nil=>simp at hp
    | cons a p=>
      cases p with
      | nil=>simp at hp;omega
      | cons b p=>
        cases p with
        | nil=>simp at hp;omega
        | cons c p=>
          have hp':p.length=3*h := by simp at hp;omega
          let S:=residueSlot q X j h l k
          have he:residueTree q X j (h+1) l k=.gate false (.gate false (S 0) (S 1)) (.gate false (S 2) (S 3)) := rfl
          rw [he,nodeValue_cons]
          have hs:(if a then nodeValue (.gate false (S 2) (S 3)) (b::c::p)
              else nodeValue (.gate false (S 0) (S 1)) (b::c::p))=nodeValue (S (branchNum a b)) (c::p) := by
            rw [nodeValue_cons,nodeValue_cons]
            cases a <;> cases b <;> rfl
          rw [hs]
          unfold S residueSlot residueLeafTest
          change _↔legalWalk q (heapAddr ([a,b,c]++p)) (h+1) ∧ prefixBit X j (l+walkIndex (heapAddr ([a,b,c]++p)) (h+1))%q=walkResidue q (heapAddr ([a,b,c]++p)) (h+1) k
          rw [legalWalk_cons _ _ _ _ _ _ hp',walkIndex_cons _ _ _ _ _ hp',walkResidue_cons _ _ _ _ _ _ _ hp']
          by_cases hr:branchNum a b<q
          · rw [if_pos hr,nodeValue_cons]
            cases c <;> simp [hr,ih _ _ _ hp',residueLeafTest,Nat.add_assoc]
          · rw [if_neg hr,uniform_false_node]
            simp [hr]

theorem hostTree_value_after {k : Nat} (s : Nat→Perfect k) (g i : Nat) (p : List Bool)
    (hp:g≤p.length) :
    nodeValue (hostTree s g i) p=nodeValue (s (i+pathNumber (p.take g))) (p.drop g) := by
  have ht:(p.take g).length=g := by simp [List.length_take,hp]
  have hd:=hostTree_descend s g i (p.take g) ht
  have hnum:i+heapAddr (p.take g)-2^g=i+pathNumber (p.take g) := by
    unfold pathNumber
    rw [ht]
    have hb:2^g≤heapAddr (p.take g) := by simpa [ht] using (heapAddr_bounds (p.take g)).1
    omega
  rw [hnum] at hd
  unfold nodeValue
  have he:=descend_append (hostTree s g i) (p.take g) (p.drop g)
  rw [List.take_append_drop,hd] at he
  rw [he];rfl

def sourceLeafTest (q : Nat) (X : Bits) (t h g v : Nat) : Prop :=
  let s:=v/2^(3*h)-2^g
  s=(t+1)*q∨s<(t+1)*q∧residueLeafTest q X (s/q) h 0 (s%q) v

theorem sourceLeafTest_exact (q : Nat) (X : Bits) (t h g v : Nat)
    (hv:2^(3*h+g)≤v) (hu:v<2^(3*h+g+1)) :
    sourceLeafTest q X t h g v↔nodeValue (mfvHost q X t h g) (pathOf v)=true := by
  have h0:v≠0 := by have := Nat.two_pow_pos (3*h+g);omega
  have hl:v.log2=3*h+g := (Nat.log2_eq_iff h0).mpr ⟨hv,hu⟩
  have hs:=pathOf_spec v h0
  have hp:(pathOf v).length=3*h+g := hs.1.trans hl
  have ht:((pathOf v).take g).length=g := by simp [List.length_take,hp]
  have hd:((pathOf v).drop g).length=3*h := by simp [hp]
  have hS:heapAddr ((pathOf v).take g)=v/2^(3*h) := by
    have hh:=pathOf_prefix_number v g h0 (by omega)
    rwa [hl,show 3*h+g-g=3*h by omega] at hh
  unfold mfvHost sourceLeafTest
  rw [hostTree_value_after _ g 0 _ (by omega),Nat.zero_add, pathNumber,ht,hS]
  unfold residueSlots
  let s:=v/2^(3*h)-2^g
  change _↔nodeValue (if s<(t+1)*q then _ else _) _=true
  by_cases hS':s<(t+1)*q
  · rw [if_pos hS',residueLeaf_exact _ _ _ _ _ _ _ hd]
    have hh:heapAddr (pathOf v)=heapAddr ((pathOf v).take g++(pathOf v).drop g) := by rw [List.take_append_drop]
    have hP (i : Nat) (hi:i<h) : pairDigit v i=pairDigit (heapAddr ((pathOf v).drop g)) i := by
      calc
        _=pairDigit (heapAddr ((pathOf v).take g++(pathOf v).drop g)) i := congrArg (fun x=>pairDigit x i) (hs.2.symm.trans hh)
        _=_ := pairDigit_suffix ((pathOf v).take g) ((pathOf v).drop g) i (by omega)
    have hD (i : Nat) (hi:i<h) : sideDigit v i=sideDigit (heapAddr ((pathOf v).drop g)) i := by
      calc
        _=sideDigit (heapAddr ((pathOf v).take g++(pathOf v).drop g)) i := congrArg (fun x=>sideDigit x i) (hs.2.symm.trans hh)
        _=_ := sideDigit_suffix ((pathOf v).take g) ((pathOf v).drop g) i (by omega)
    have hI:=walkIndex_congr v (heapAddr ((pathOf v).drop g)) h hD
    have hR:=walkResidue_congr q v (heapAddr ((pathOf v).drop g)) h (s%q) (fun i hi=>⟨hP i hi,hD i hi⟩)
    have hL:legalWalk q v h↔legalWalk q (heapAddr ((pathOf v).drop g)) h := by
      unfold legalWalk
      constructor <;> intro H i hi
      · rw [←hP i hi];exact H i hi
      · rw [hP i hi];exact H i hi
    change (s=(t+1)*q∨s<(t+1)*q∧residueLeafTest q X (s/q) h 0 (s%q) v)↔_
    have hn:s≠(t+1)*q := by omega
    simp [residueLeafTest,hL,hI,hR,hS',hn,s]
  · rw [if_neg hS',uniform_node _ _ _ (by omega)]
    change (s=(t+1)*q∨s<(t+1)*q∧_)↔_
    simp [hS',s]

#print axioms residueLeaf_exact
#print axioms hostTree_value_after
#print axioms sourceLeafTest_exact
end
end PaperI.MFV
