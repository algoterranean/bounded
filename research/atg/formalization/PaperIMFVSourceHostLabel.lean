import PaperIMFVSourceLabel

/-! Global host labels, including all padding and actual gate addresses. -/
namespace PaperI.MFV
open PaperI.Native
noncomputable section
set_option maxHeartbeats 2000000

theorem hostTree_label_before {k : Nat} (s : Nat→Perfect k) (g i : Nat) (p : List Bool)
    (hp:p.length<g) : nodeLabel (hostTree s g i) p=false := by
  induction g generalizing i p with
  | zero=>omega
  | succ g ih=>
    cases p with
    | nil=>rfl
    | cons b p=>
      have hh:p.length<g := by simp at hp;omega
      unfold hostTree
      rw [label_gate_cons]
      cases b <;> simp [ih _ _ hh]

theorem hostTree_label_after {k : Nat} (s : Nat→Perfect k) (g i : Nat) (p : List Bool)
    (hp:g≤p.length) :
    nodeLabel (hostTree s g i) p=nodeLabel (s (i+pathNumber (p.take g))) (p.drop g) := by
  have htake:(p.take g).length=g := by simp [List.length_take, hp]
  have hd:=hostTree_descend s g i (p.take g) htake
  have hnum: i+heapAddr (p.take g)-2^g=i+pathNumber (p.take g) := by
    have hb:2^g≤heapAddr (p.take g) := by simpa [htake] using (heapAddr_bounds (p.take g)).1
    unfold pathNumber
    rw [htake]
    omega
  rw [hnum] at hd
  unfold nodeLabel
  have he:=descend_append (hostTree s g i) (p.take g) (p.drop g)
  rw [List.take_append_drop,hd] at he
  rw [he]
  rfl

def sourceGateTest (q t g v : Nat) : Prop :=
  v≠0 ∧ ∃ u, v.log2=g+3*u+2 ∧
    v/2^(v.log2-g)<2^g+(t+1)*q ∧ ∀ i≤u, v/2^(3*i)%4<q

theorem sourceGateTest_exact (q : Nat) (X : Bits) (t h g v : Nat)
    (hv:v<2^(3*h+g)) : sourceGateTest q t g v↔nodeLabel (mfvHost q X t h g) (pathOf v)=true := by
  by_cases h0:v=0
  · subst v
    have hpath:pathOf 0=[] := by simp [pathOf]
    rw [hpath]
    unfold sourceGateTest mfvHost
    simp only [ne_eq,not_true_eq_false,false_and]
    by_cases hg:g=0
    · subst g
      unfold hostTree residueSlots
      split
      · rw [residueLabel_exact _ _ _ _ _ _ [] (by simp)]
        simp [residueLabelTest]
      · simp [uniform_label]
    · rw [hostTree_label_before _ _ _ [] (by simp;omega)]
      simp
  · have hs:=pathOf_spec v h0
    have hp:(pathOf v).length≤3*h+g := by
      have hb:2^(pathOf v).length≤v := by have hb:=(heapAddr_bounds (pathOf v)).1; rwa [hs.2] at hb
      by_contra! hn
      have hh:=Nat.pow_le_pow_right (by decide:0<2) (show 3*h+g≤(pathOf v).length by omega)
      omega
    by_cases hg:g≤(pathOf v).length
    · have htake:(pathOf v |>.take g).length=g := by simp [List.length_take,hg]
      have hslot:heapAddr ((pathOf v).take g)=v/2^(v.log2-g) := pathOf_prefix_number v g h0 (by rwa [hs.1] at hg)
      unfold mfvHost
      rw [hostTree_label_after _ g 0 _ hg,Nat.zero_add]
      have he:pathNumber ((pathOf v).take g)=v/2^(v.log2-g)-2^g := by rw [pathNumber,htake,hslot]
      have hlow:2^g≤v/2^(v.log2-g) := by rw [←hslot];simpa [htake] using (heapAddr_bounds ((pathOf v).take g)).1
      have hdrop:((pathOf v).drop g).length=v.log2-g := by simp [hs.1]
      rw [he]
      unfold residueSlots sourceGateTest
      by_cases H:v/2^(v.log2-g)-2^g<(t+1)*q
      · rw [if_pos H,residueLabel_exact _ _ _ _ _ _ _ (by omega)]
        simp only [residueLabelTest,hdrop]
        constructor
        · rintro ⟨_,u,hu,hS,hD⟩
          refine ⟨u,by omega,?_⟩
          intro i hi
          have he':heapAddr (pathOf v)=heapAddr ((pathOf v).take g++(pathOf v).drop g) := by rw [List.take_append_drop]
          have hD':=heapAddr_suffix_digit ((pathOf v).take g) ((pathOf v).drop g) (3*i) (by omega)
          rw [←he',hs.2] at hD'
          rw [←hD']; exact hD i hi
        · rintro ⟨u,hu,hD⟩
          refine ⟨h0,u,by omega,by omega,?_⟩
          intro i hi
          have he':heapAddr (pathOf v)=heapAddr ((pathOf v).take g++(pathOf v).drop g) := by rw [List.take_append_drop]
          have hD':=heapAddr_suffix_digit ((pathOf v).take g) ((pathOf v).drop g) (3*i) (by omega)
          rw [←he',hs.2] at hD'
          rw [hD']; exact hD i hi
      · rw [if_neg H,uniform_label]
        simp only [Bool.false_eq_true,iff_false,not_and,not_exists,not_and]
        intro _ u _ hh
        omega
    · unfold mfvHost sourceGateTest
      rw [hostTree_label_before _ _ _ _ (by omega)]
      simp only [Bool.false_eq_true,iff_false,not_and,not_exists]
      intro _ u hh
      omega

#print axioms hostTree_label_before
#print axioms hostTree_label_after
#print axioms sourceGateTest_exact
end
end PaperI.MFV
