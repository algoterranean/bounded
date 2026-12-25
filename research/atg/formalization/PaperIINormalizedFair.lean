import PaperIINormalizedCleanup
/-! Connect actual bounded fair descriptor output to the actual
normalized search generator construction. This does not run any listed
source at synthesis time. -/
namespace ATG.PaperII.NormalizedFair
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer
open ATG.PaperII.NormalizedSearch
abbrev Bits := PaperI.Native.Bits

def sources (l : List Bits) : List Code := l.filterMap (parseMarked .search)
def compiled (x : Bits) (l : List Bits) : List Code := (sources l).map (fun C=>code C x)

theorem legal_source (w : Bits) (C : Code) (h:parseMarked .search w=some C) :
    Legal .search C := by
  obtain ⟨body,hs,hq,hl,hr,ha⟩:=parseMarked_exact h
  refine ⟨hq,?_,ha⟩
  rw [hr]
  simp [bodyRows]

theorem all_source_legal (l : List Bits) : ∀ C∈sources l,Legal .search C := by
  intro C h
  obtain ⟨w,hw,hp⟩:=List.mem_filterMap.mp h
  exact legal_source w C hp

theorem all_compiled_legal (x : Bits) (l : List Bits) : ∀ C∈compiled x l,Legal .decision C := by
  intro C h
  obtain ⟨D,hd,rfl⟩:=List.mem_map.mp h
  exact code_legal _ _ (all_source_legal _ _ hd)

theorem source_bound (l : List Bits) :
    ((sources l).map Code.q).sum≤(l.map List.length).sum ∧ (sources l).length≤l.length := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons w l ih =>
    unfold sources at *
    rw [List.filterMap_cons]
    cases h:parseMarked .search w with
    | none => simp; omega
    | some C =>
      have hq:=parseMarked_length h
      simp
      omega

theorem total_states (x : Bits) (l : List Bits) :
    ((compiled x l).map Code.q).sum=((sources l).map Code.q).sum*(x.length+2)+6*(sources l).length := by
  unfold compiled
  have hh (cs : List Code) : ((cs.map (fun C=>code C x)).map Code.q).sum=
      (cs.map Code.q).sum*(x.length+2)+6*cs.length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      change 1+c.q*(x.length+2)+5+((cs.map Code.q).sum*(x.length+2)+6*cs.length)=_
      rw [Nat.add_mul, Nat.mul_add]
      omega
  exact hh _

theorem fair_state_bound (P : Code) (m : Nat) (x : Bits) :
    ((compiled x (committed (producerOut P m m))).map Code.q).sum≤m*(x.length+8) := by
  rw [total_states]
  have h1:=source_bound (committed (producerOut P m m))
  have h2:=committed_actual_bounds P m m
  have hs:=Nat.le_trans h1.1 h2.1
  have hl:=Nat.le_trans h1.2 h2.2
  have hm:=Nat.mul_le_mul_right (x.length+2) hs
  calc
    ((sources (committed (producerOut P m m))).map Code.q).sum*(x.length+2)+6*(sources (committed (producerOut P m m))).length
        ≤ m*(x.length+2)+6*m := Nat.add_le_add hm (Nat.mul_le_mul_left 6 hl)
    _ = m*(x.length+8) := by rw [Nat.mul_comm 6 m,←Nat.mul_add]

theorem fair_word_bound (P : Code) (m : Nat) (x : Bits) :
    let B:=m*(x.length+8)
    (((compiled x (committed (producerOut P m m))).map (markedCode .decision)).map List.length).sum
      ≤3*B+972*B*(B+24) := by
  intro B
  let cs:=compiled x (committed (producerOut P m m))
  let s:=(cs.map Code.q).sum
  have hs:s≤B:=fair_state_bound P m x
  have h:=list_word_budget cs (all_compiled_legal x _)
  have hm:=Nat.mul_le_mul hs (show s+24≤B+24 by omega)
  rw [Nat.mul_assoc 972] at h ⊢
  change (((cs.map (markedCode .decision)).map List.length).sum)≤3*s+972*(s*(s+24)) at h
  change (((cs.map (markedCode .decision)).map List.length).sum)≤3*B+972*(B*(B+24))
  omega

theorem compiled_append (x : Bits) (l r : List Bits) :
    compiled x (l++r)=compiled x l++compiled x r := by
  simp [compiled,sources,List.filterMap_append]

theorem fair_compiled_prefix (P : Code) (t n : Nat) (x : Bits) (l : List Bits) (r : Bits)
    (hp:parseMarked .search (markedCode .search P)=some P)
    (ht:t≤n) (h:producerOut P t t=frames l++r) :
    ∃ suffix,compiled x (committed (producerOut P n n))=compiled x l++suffix := by
  obtain ⟨s,hs⟩:=fair_varying_horizon P t n l r hp ht h
  rw [hs,compiled_append]
  exact ⟨_,rfl⟩

#print axioms legal_source
#print axioms all_source_legal
#print axioms all_compiled_legal
#print axioms source_bound
#print axioms total_states
#print axioms fair_state_bound
#print axioms fair_word_bound
#print axioms compiled_append
#print axioms fair_compiled_prefix

end ATG.PaperII.NormalizedFair
