import GrammarParseNodes

/-! Shared complete one-hot node array, with polynomial address bound,
exact row decoding, and no arbitrary parse-table oracle. -/
namespace ATG.GrammarParsePacked
open ATG.GrammarParseNodes ATG.GrammarRecords ATG.GrammarPumping
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.GrammarCYK ATG.MonotoneTV0

def cap (q n N : Nat) := q+n+N+1

def field (v : Node) : Nat → Nat
  | 0 => v.label
  | 1 => v.lo
  | 2 => v.hi
  | 3 => v.parent
  | 4 => v.left
  | 5 => v.right
  | _ => if v.branch then 1 else 0

def pbit (P : List Bool) (j k v : Nat) : Prop := rawBit (idx j k v) P

def Encodes (q n N : Nat) (f : Nat→Node) (P : List Bool) : Prop :=
  ∀ j<N,∀ k≤6, field (f j) k≤cap q n N ∧
    ∀ v≤cap q n N,pbit P j k v ↔ v=field (f j) k

def Shape (q n N : Nat) (P : List Bool) : Prop :=
  (∀ j<N,∀ k≤6,∃ v≤cap q n N,∀ x≤cap q n N,pbit P j k x ↔ x=v) ∧
  (∀ j<N,pbit P j 6 0 ∨ pbit P j 6 1)

theorem Encodes.shape {q n N : Nat} {f : Nat→Node} {P : List Bool}
    (h : Encodes q n N f P) : Shape q n N P := by
  refine ⟨fun j hj k hk=>⟨field (f j) k,(h j hj k hk).1,(h j hj k hk).2⟩,?_⟩
  intro j hj
  cases hb : (f j).branch
  · exact Or.inl (((h j hj 6 (by omega)).2 0 (by unfold cap; omega)).mpr (by simp [field,hb]))
  · exact Or.inr (((h j hj 6 (by omega)).2 1 (by unfold cap; omega)).mpr (by simp [field,hb]))

theorem Shape.decodes {q n N : Nat} {P : List Bool} (h : Shape q n N P) :
    ∃ f : Nat→Node,Encodes q n N f P := by
  classical
  let val (j k : Nat) := if hj : j<N ∧ k≤6 then Classical.choose (h.1 j hj.1 k hj.2) else 0
  have hv (j k : Nat) (hj : j<N) (hk : k≤6) :
      val j k≤cap q n N ∧ ∀ x≤cap q n N,pbit P j k x ↔ x=val j k := by
    have hh := Classical.choose_spec (h.1 j hj k hk)
    simpa [val,hj,hk] using hh
  let f (j : Nat) : Node :=
    ⟨val j 0,val j 1,val j 2,val j 3,val j 4,val j 5,decide (val j 6=1)⟩
  refine ⟨f,fun j hj k hk=>?_⟩
  have hb : val j 6=0 ∨ val j 6=1 := by
    rcases h.2 j hj with h0|h1
    · exact Or.inl (((hv j 6 hj (by omega)).2 0 (by unfold cap; omega)).mp h0).symm
    · exact Or.inr (((hv j 6 hj (by omega)).2 1 (by unfold cap; omega)).mp h1).symm
  have he : field (f j) k=val j k := by
    have hk' : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
    rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try rfl
    rcases hb with h0|h1
    · simp [f,field,h0]
    · simp [f,field,h1]
  rw [he]
  exact hv j k hj hk

def normalized (f : Nat→Node) (j : Nat) : Node :=
  if (f j).branch then f j else {f j with left:=0,right:=0}

theorem normalized_labels (f : Nat→Node) (j : Nat) :
    (normalized f j).label=(f j).label ∧ (normalized f j).lo=(f j).lo ∧
    (normalized f j).hi=(f j).hi ∧ (normalized f j).parent=(f j).parent ∧
    (normalized f j).branch=(f j).branch := by
  unfold normalized; split <;> simp

theorem normalized_branch (f : Nat→Node) (j : Nat) (h : (f j).branch=true) :
    normalized f j=f j := by simp [normalized,h]

theorem normalized_valid {q n N : Nat} {rs : List Rule} {F : List Bool} {f : Nat→Node}
    (h : TreeLocal q n N rs F f) : TreeLocal q n N rs F (normalized f) := by
  obtain ⟨hn,hN,ha,hlo,hhi,hpa,hrows,hparents⟩ := h
  have hh (j : Nat) := normalized_labels f j
  refine ⟨hn,hN,by rw [(hh 0).1]; exact ha,by rw [(hh 0).2.1]; exact hlo,
    by rw [(hh 0).2.2.1]; exact hhi,by rw [(hh 0).2.2.2.1]; exact hpa,?_ ,?_⟩
  · intro j hj
    have hrow := hrows j hj
    unfold RowOK at hrow ⊢
    dsimp only at hrow ⊢
    by_cases hb : (f j).branch=true
    · rw [normalized_branch _ _ hb]
      simp only [if_pos hb] at hrow ⊢
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := hrow
      rw [(hh _).1,(hh _).1,(hh _).2.1,(hh _).2.2.1,(hh _).2.1,(hh _).2.2.1,
          (hh _).2.2.2.1,(hh _).2.2.2.1]
      exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
    · simp only [normalized,hb,if_neg] at ⊢
      simpa only [if_neg hb] using hrow
  · intro j hj hj'
    have hp := hparents j hj hj'
    unfold ParentOK at hp ⊢
    rw [(hh j).2.2.2.1]
    rw [normalized_branch _ _ hp.2.2.1]
    exact hp

theorem normalized_fields_bound {q n N : Nat} {rs : List Rule} {F : List Bool} {f : Nat→Node}
    (h : TreeLocal q n N rs F f) :
    ∀ j<N, ∀ k≤6, field (normalized f j) k≤cap q n N := by
  intro j hj k hk
  obtain ⟨hn,hN,ha,hlo,hhi,hpa,hrows,hparents⟩ := h
  have hrow := hrows j hj
  unfold RowOK at hrow
  dsimp only at hrow
  have hp : (f j).parent≤N := by
    by_cases he : j=0
    · rw [he,hpa]; omega
    · have hpar := hparents j hj (by omega)
      exact (hpar.2.1.trans hj).le
  by_cases hb : (f j).branch=true
  · rw [normalized_branch _ _ hb]
    simp only [if_pos hb] at hrow
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := hrow
    have hk' : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
    rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [field,hb,cap] <;> omega
  · simp only [if_neg hb] at hrow
    obtain ⟨h1,h2,h3,h4,h5⟩ := hrow
    have hk' : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
    rcases hk' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [normalized,hb,field,cap] <;> omega

noncomputable def packed (q n N : Nat) (f : Nat→Node) : List Bool := by
  classical
  exact trim (List.ofFn fun i : Fin (idx N 6 (cap q n N)+1) =>
    if ∃ j<N,∃ k≤6,field (f j) k≤cap q n N ∧ i.val=idx j k (field (f j) k)
    then true else false)

theorem packed_length (q n N : Nat) (f : Nat→Node) :
    (packed q n N f).length≤ idx N 6 (cap q n N)+1 := by
  unfold packed; exact (trim_length _).trans (le_of_eq List.length_ofFn)

theorem packed_encodes (q n N : Nat) (f : Nat→Node)
    (hf : ∀ j<N,∀ k≤6,field (f j) k≤cap q n N) :
    Encodes q n N f (packed q n N f) := by
  classical
  intro j hj k hk
  refine ⟨hf j hj k hk,fun v hv=>?_⟩
  have hlen : idx j k v< idx N 6 (cap q n N)+1 := by
    have hh := pair_monotone (pair_monotone (Nat.le_of_lt hj) hk) hv
    unfold idx; omega
  unfold pbit packed
  rw [trim_bit]
  unfold rawBit
  rw [List.getElem?_ofFn]
  simp only [hlen,dif_pos,Option.getD_some]
  simp
  constructor
  · rintro ⟨j',hj',k',hk',hf',he⟩
    obtain ⟨hpair,hval⟩ := pair_injective he
    obtain ⟨rfl,rfl⟩ := pair_injective hpair
    exact hval
  · intro he
    exact ⟨j,hj,k,hk,hf j hj k hk,by rw [he]⟩

theorem full_packed_tree {q n : Nat} {rs : List Rule} {F : List Bool}
    (hv : ∀ r∈rs,ValidRule q r) (hn : n≤F.length)
    (hd : Derive rs 0 (F.take n)) :
    ∃ N f P, TreeLocal q n N rs F f ∧ Canon P ∧
      P.length≤ idx N 6 (cap q n N)+1 ∧ Encodes q n N f P := by
  obtain ⟨N,f,h⟩ := derives_treeLocal hv hn hd
  exact ⟨N,normalized f,packed q n N (normalized f),normalized_valid h,trim_canon _,
    packed_length _ _ _ _,packed_encodes _ _ _ _ (normalized_fields_bound h)⟩

#print axioms Encodes.shape
#print axioms Shape.decodes
#print axioms normalized_labels
#print axioms normalized_branch
#print axioms normalized_valid
#print axioms normalized_fields_bound
#print axioms packed_length
#print axioms packed_encodes
#print axioms full_packed_tree
end ATG.GrammarParsePacked
