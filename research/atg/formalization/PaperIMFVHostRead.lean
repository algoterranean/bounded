import PaperIMFVResidueRead

/-! Actual reverse value array from an existing modular prefix. The
host OR value uses bounded selection among exactly its slots, and the
residue descendants are read by endpoint tests along their own paths. -/
namespace PaperI.MFV
open PaperI.Native PaperI.NativeFormula ATGPaperIIIModSyntax ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 2000000

theorem uniform_node (h : Nat) (b : Bool) (p : List Bool) (hp:p.length≤h) : nodeValue (uniform h b) p=b := by
  induction h generalizing p with
  | zero=>
    cases p with
    | nil=>rfl
    | cons c p=>simp at hp
  | succ h ih=>
    cases p with
    | nil=>rw [nodeValue_nil,uniform_value]
    | cons c p=>
      have hp':p.length≤h := by simp at hp;omega
      unfold uniform
      rw [nodeValue_cons]
      simp [ih p hp']

def slotRead (q : Nat) (Z : Bits) (t h i : Nat) (p : List Bool) : Bool :=
  if i<(t+1)*q then residueRead q Z (i/q) h 0 (i%q) p
  else if p.length≤3*h then decide (i=(t+1)*q) else false

theorem slotRead_exact (q : Nat) (hq:q=2∨q=3) (t : Nat) (X Z : Bits)
    (hm:ModLocal q t X Z) (h i : Nat) (p : List Bool) (hp:p.length≤3*h) :
    slotRead q Z t h i p=nodeValue (residueSlots q X t h i) p := by
  unfold slotRead residueSlots
  by_cases hi:i<(t+1)*q
  · rw [if_pos hi,if_pos hi]
    have hq0:0<q := by omega
    have hj:i/q≤t := by have := (Nat.div_lt_iff_lt_mul hq0).mpr hi;omega
    exact residueRead_exact q hq t X Z hm _ h 0 _ hj (Nat.mod_lt _ hq0) p
  · rw [if_neg hi,if_neg hi,if_pos hp,uniform_node _ _ _ hp]

theorem hostTree_value {k : Nat} (s : Nat→Perfect k) (g i : Nat) :
    treeValue (hostTree s g i)=true↔∃ r<2^g,treeValue (s (i+r))=true := by
  induction g generalizing i with
  | zero=>
    change treeValue (s i)=true↔∃ r<1,treeValue (s (i+r))=true
    simp
  | succ g ih=>
    change (treeValue (hostTree s g i)||treeValue (hostTree s g (i+2^g)))=true↔_
    rw [Bool.or_eq_true,ih,ih,pow_succ]
    constructor
    · rintro (⟨r,hr,hv⟩|⟨r,hr,hv⟩)
      · exact ⟨r,by omega,hv⟩
      · exact ⟨2^g+r,by omega,by simpa [Nat.add_assoc] using hv⟩
    · rintro ⟨r,hr,hv⟩
      by_cases h:r<2^g
      · exact Or.inl ⟨r,h,hv⟩
      · have he:i+2^g+(r-2^g)=i+r := by omega
        exact Or.inr ⟨r-2^g,by omega,he.symm ▸ hv⟩

def hostRead (q : Nat) (Z : Bits) (t h : Nat) : Nat→Nat→List Bool→Bool
  | 0,i,p=>slotRead q Z t h i p
  | g+1,i,[]=> (List.range (2^(g+1))).any (fun r=>slotRead q Z t h (i+r) [])
  | g+1,i,b::p=>if b then hostRead q Z t h g (i+2^g) p else hostRead q Z t h g i p

theorem hostRead_exact (q : Nat) (hq:q=2∨q=3) (t : Nat) (X Z : Bits)
    (hm:ModLocal q t X Z) (h g i : Nat) (p : List Bool) (hp:p.length≤3*h+g) :
    hostRead q Z t h g i p=nodeValue (hostTree (residueSlots q X t h) g i) p := by
  induction g generalizing i p with
  | zero=>exact slotRead_exact q hq t X Z hm h i p (by omega)
  | succ g ih=>
    cases p with
    | nil=>
      rw [hostRead,nodeValue_nil]
      apply Bool.eq_iff_iff.mpr
      rw [hostTree_value]
      simp only [List.any_eq_true,List.mem_range]
      constructor
      · rintro ⟨r,hr,hs⟩
        rw [slotRead_exact q hq t X Z hm h (i+r) [] (by simp),nodeValue_nil] at hs
        exact ⟨r,hr,hs⟩
      · rintro ⟨r,hr,hs⟩
        refine ⟨r,hr,?_⟩
        rw [slotRead_exact q hq t X Z hm h (i+r) [] (by simp),nodeValue_nil]
        exact hs
    | cons b p=>
      have hl:p.length≤3*h+g := by simp at hp;omega
      unfold hostRead hostTree
      rw [nodeValue_cons]
      cases b <;> simp [ih _ _ hl]

def reverseHeapArray (q : Nat) (Z : Bits) (t h g : Nat) : Bits :=
  trim (List.ofFn fun v:Fin (2*2^(3*h+g))=>hostRead q Z t h g 0 (pathOf v.val))

theorem reverseHeapArray_exact (q : Nat) (hq:q=2∨q=3) (t : Nat) (X Z : Bits)
    (hm:ModLocal q t X Z) (h g : Nat) :
    reverseHeapArray q Z t h g=heapArray (mfvHost q X t h g) := by
  unfold reverseHeapArray heapArray
  congr 1
  apply congrArg List.ofFn
  funext v
  have hpath:(pathOf v.val).length≤3*h+g := by
    by_cases hv:v.val=0
    · simp [pathOf,hv]
    · have hp:=pathOf_spec v.val hv
      have hb:=heapAddr_bounds (pathOf v.val)
      rw [hp.2] at hb
      by_contra! hn
      have hh:=Nat.pow_le_pow_right (by decide:0<2) (show 3*h+g+1≤(pathOf v.val).length by omega)
      rw [pow_succ] at hh
      have hv':v.val<2*2^(3*h+g):=v.isLt
      omega
  exact hostRead_exact q hq t X Z hm h g 0 _ hpath

theorem reverseHeapArray_positive (q : Nat) (hq:q=2∨q=3) (t : Nat) (X Z : Bits)
    (hm:ModLocal q t X Z) (h g : Nat) (hg:(t+1)*q<2^g) :
    HeapEval (2^(3*h+g)) (heapWord (mfvHost q X t h g)) (reverseHeapArray q Z t h g) ∧
      bitAt (reverseHeapArray q Z t h g) 1 := by
  rw [reverseHeapArray_exact q hq t X Z hm]
  refine ⟨heapArray_valid _, (heapArray_forces_root _).mpr ?_⟩
  unfold mfvHost
  apply (hostTree_value _ _ _).mpr
  refine ⟨(t+1)*q,hg,?_⟩
  simp [residueSlots,uniform_value]

#print axioms uniform_node
#print axioms slotRead_exact
#print axioms hostTree_value
#print axioms hostRead_exact
#print axioms reverseHeapArray_exact
#print axioms reverseHeapArray_positive
end
end PaperI.MFV
