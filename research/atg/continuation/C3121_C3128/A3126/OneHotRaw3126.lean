import PaperII
import Product3126
namespace A3126
open ATG.PaperII

def pos (n : Nat) : List Literal := (List.range n).map (fun i=>⟨i,true⟩)
def negatives (n : Nat) : CNF :=
  (List.range n).flatMap fun i=>((List.range n).filter (fun j=>i<j)).map
    (fun j=>[(⟨i,false⟩ : Literal),⟨j,false⟩])
def oneHotCNF (n : Nat) : CNF := pos n :: negatives n

theorem pair_clause_mem (n i j : Nat) (hij : i<j) (hj : j<n) :
    [(⟨i,false⟩ : Literal),⟨j,false⟩]∈oneHotCNF n := by
  have hi : i<n := by omega
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [hij]⟩,rfl⟩

theorem oneHotCNF_width (n : Nat) : formulaWidth (oneHotCNF n)=n := by
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro c hc l hl
    rcases List.mem_cons.mp hc with rfl|hc
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      have := List.mem_range.mp hi
      simp; omega
    · obtain ⟨i,hi,hd⟩:=List.mem_flatMap.mp hc
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hd
      have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl|rfl <;> simp <;> omega
  · by_cases h : n=0
    · omega
    · have hmem : (⟨n-1,true⟩ : Literal) ∈ pos n :=
        List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),rfl⟩
      have hl := Selector.literal_lt_width (show pos n∈oneHotCNF n from by simp [oneHotCNF]) hmem
      simp at hl;omega

/-- Actual literal native marked Val of the one-hot CNF forces exactly one
    verifying true coordinate, independently of other receipt fields. -/
theorem raw_onehot_unique (n : Nat) (a : Word)
    (hv : RawParser.verify (encodeCNF (oneHotCNF n)) (a++[true])=true) :
    a.length=n ∧ ∃ i<n,a[i]?=some true ∧ ∀ j<n,j≠i→a[j]?=some false := by
  have hm : RawParser.stripMarker (a++[true])=some a :=
    (RawParser.stripMarker_iff _ _).mpr rfl
  simp only [RawParser.verify,RawParser.parse_complete,hm] at hv
  obtain ⟨hlen,hbody⟩:=(Selector.semantic_iff _ _).mp hv
  rw [oneHotCNF_width] at hlen
  obtain ⟨l,hl,hlt⟩:=hbody (pos n) (by simp [oneHotCNF])
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hl
  have hi' := List.mem_range.mp hi
  have hiTrue : a[i]?=some true := by
    unfold litTrue at hlt
    split at hlt
    · contradiction
    · rename_i b hb
      have : b=true := by simpa using hlt
      simpa [this] using hb
  refine ⟨hlen,i,hi',hiTrue,?_⟩
  intro j hj hneq
  by_cases hfalse : a[j]?=some false
  · exact hfalse
  have jlt : j<a.length := by omega
  have hjTrue : a[j]?=some true := by
    rw [List.getElem?_eq_getElem jlt] at *
    cases he:a[j] <;> simp_all
  have badPair : ∀ u v,u<n→v<n→u<v→a[u]?=some true→a[v]?=some true→False := by
    intro u v hu hv huv hut hvt
    obtain ⟨l,hl,ht⟩:=hbody _ (pair_clause_mem n u v huv hv)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl <;> simp [litTrue,hut,hvt] at ht
  rcases Nat.lt_or_gt_of_ne hneq with hji|hij
  · exact False.elim (badPair j i hj hi' hji hjTrue hiTrue)
  · exact False.elim (badPair i j hi' hj hij hiTrue hjTrue)

theorem ones_all_false (a : Word)
    (h : ∀ j<a.length,a[j]?=some false) : ones a=0 := by
  induction a with
  | nil=>rfl
  | cons b bs ih =>
    have hb := h 0 (by simp)
    simp at hb
    subst b
    have ht : ∀ j<bs.length,bs[j]?=some false := by
      intro j hj
      simpa using h (j+1) (by simp; omega)
    simp [ones,ih ht]

theorem ones_unique (a : Word) (i : Nat) (hi : i<a.length)
    (ht : a[i]?=some true)
    (h : ∀ j<a.length,j≠i→a[j]?=some false) : ones a=1 := by
  induction a generalizing i with
  | nil=>simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp at ht
      subst b
      have htail : ∀ j<bs.length,bs[j]?=some false := by
        intro j hj
        simpa using h (j+1) (by simp; omega) (by omega)
      simp [ones,ones_all_false bs htail]
    | succ i =>
      have hb := h 0 (by simp) (by omega)
      simp at hb
      subst b
      have hi' : i<bs.length := by simp at hi; omega
      have ht' : bs[i]?=some true := by simpa using ht
      have htail : ∀ j<bs.length,j≠i→bs[j]?=some false := by
        intro j hj hne
        simpa using h (j+1) (by simp; omega) (by omega)
      simp [ones,ih i hi' ht' htail]

theorem raw_onehot_controller (n : Nat) (a : Word)
    (hv : RawParser.verify (encodeCNF (oneHotCNF n)) (a++[true])=true) :
    controlRun (oneHotStep n) (0,0) a=some (n,1) := by
  obtain ⟨ha,i,hi,ht,hf⟩:=raw_onehot_unique n a hv
  exact (oneHot_accept_iff n a).mpr ⟨ha,ones_unique a i (by omega) ht
    (fun j hj hne=>hf j (by omega) hne)⟩

#print axioms pair_clause_mem
#print axioms oneHotCNF_width
#print axioms raw_onehot_unique
#print axioms ones_all_false
#print axioms ones_unique
#print axioms raw_onehot_controller
end A3126
