import PaperIHardJoinedGenerator

/-! Explicit polynomial budget for the genuine joined hard generator.
Both static mask size and every numeric advice offset are charged. -/
namespace PaperI.HardNative
open PaperI.Native ATG.PaperII ATG.GuardedGateCompiler
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem flatMap_length_le {α β : Type} (L : List α) (f : α→List β) (B : Nat)
    (H : ∀ a∈L,(f a).length≤B) : (L.flatMap f).length≤L.length*B := by
  induction L with
  | nil=>simp
  | cons a as ih=>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h1:=H a (by simp)
    have h2:=ih (fun z hz=>H z (by simp [hz]))
    omega

def clauseCountCap (L : Layout) := L.k+1+(L.k+1)*L.N*L.N+1+L.k*L.N*L.N

theorem pathCNF_count (L : Layout) : (pathCNF L).length≤clauseCountCap L := by
  have h1 : (layerCNF L).length=L.k+1 := by simp [layerCNF]
  have h2 : (exclCNF L).length≤(L.k+1)*(L.N*L.N) := by
    unfold exclCNF
    apply (flatMap_length_le _ _ (L.N*L.N) _).trans (by simp)
    intro j hj
    apply (flatMap_length_le _ _ L.N _).trans (by simp)
    intro u hu
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have h3 : (transCNF L).length=L.k*(L.N*L.N) := by
    unfold transCNF
    simp [List.length_flatMap,List.map_const,List.sum_replicate]
  simp only [pathCNF,List.length_append,h1,h3,rootCNF,List.length_singleton,clauseCountCap,Nat.mul_assoc]
  omega

theorem pathCNF_clause_bound (L : Layout) : ∀ c∈pathCNF L,c.length≤max 2 L.N := by
  intro c hc
  simp only [pathCNF,List.mem_append] at hc
  rcases hc with ((hc|hc)|hc)|hc
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hc;simp
  · obtain ⟨j,hj,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨u,hu,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc;simp
  · simp [rootCNF] at hc;subst c;simp
  · obtain ⟨j,hj,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨u,hu,hc⟩:=List.mem_flatMap.mp hc
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc;simp

theorem literal_size (l : Literal) : (encodeLiteral l).length=3*(l.zeroBasedName+1)+6 := by
  unfold encodeLiteral
  have h : (if l.positive then tokenPos else tokenNeg).length=3 := by split <;> rfl
  rw [List.length_append,List.length_append,h]
  simp [List.flatMap_def,List.length_flatten,List.map_replicate,List.sum_replicate,tokenStroke,tokenEnd]
  omega

theorem clause_size_bound (L : Layout) (H : Fits L) (c : List Literal) (hc : c∈pathCNF L) :
    (encodeClause c).length≤6+max 2 L.N*(3*pathWidth L+6) := by
  have h := flatMap_length_le c encodeLiteral (3*pathWidth L+6) (fun l hl=>by
    rw [literal_size]
    have :=pathCNF_name_bound L H c hc l hl
    omega)
  rw [List.flatMap_def] at h
  have h' := Nat.mul_le_mul_right (3*pathWidth L+6) (pathCNF_clause_bound L c hc)
  unfold encodeClause
  simp only [List.length_append]
  change 3+((c.map encodeLiteral).flatten).length+3≤_
  omega

def pathBitCap (L : Layout) := clauseCountCap L*(6+max 2 L.N*(3*pathWidth L+6))+1

theorem pathCNF_bits (L : Layout) (H : Fits L) :
    (encodeCNF (pathCNF L)).length≤pathBitCap L := by
  have h:=flatMap_length_le (pathCNF L) encodeClause _ (clause_size_bound L H)
  rw [List.flatMap_def] at h
  have h':=Nat.mul_le_mul_right (6+max 2 L.N*(3*pathWidth L+6)) (pathCNF_count L)
  unfold encodeCNF pathBitCap
  simp only [List.length_append,List.length_singleton]
  omega

def codeBitCap (q : Nat) := q+1+q*36*(q+14)+1

theorem code_bits (L : Layout) : (marked L).length≤codeBitCap L.q := by
  rw [marked_length]
  have hw : rowWidth .search L.q≤L.q+14 := by
    unfold rowWidth width fields
    dsimp only
    have :=Nat.log2_le_self (L.q+1)
    omega
  unfold codeBitCap
  have :=Nat.mul_le_mul_left (L.q*36) hw
  omega

/-- A fixed polynomial in the actual branching width. No hidden number
of short-table answers, literal names, or output bits is uncharged. -/
def joinedPoly (N : Nat) := codeBitCap (N*N)+
  ((N+1)+(N+1)*N*N+1+N*N*N)*(6+(N+2)*(3*((N+1)*N)+6))+1

theorem joined_bound (t : Nat) (ht : 3≤t) (P : Nat→Nat→Nat)
    (hP : ∀ i<heightK t,∀ v<widthN t,P i v<widthN t) :
    (joined (hardLayout t P)).length≤joinedPoly (widthN t) := by
  let L:=hardLayout t P
  have H:=hardLayout_fits t ht P hP
  have hk : L.k≤L.N := by change t/2≤2^t;have :=exp_room t ht;omega
  have hcount : clauseCountCap L≤(L.N+1)+(L.N+1)*L.N*L.N+1+L.N*L.N*L.N := by
    unfold clauseCountCap
    gcongr <;> omega
  have hwidth : pathWidth L≤(L.N+1)*L.N := by unfold pathWidth;gcongr
  have hmax : max 2 L.N≤L.N+2 := by omega
  have hsize : pathBitCap L≤((L.N+1)+(L.N+1)*L.N*L.N+1+L.N*L.N*L.N)*(6+(L.N+2)*(3*((L.N+1)*L.N)+6))+1 := by
    unfold pathBitCap
    gcongr
  have hcode:=code_bits L
  have hpath:=(pathCNF_bits L H).trans hsize
  change (marked L++encodeCNF (pathCNF L)).length≤_
  rw [List.length_append]
  change _≤codeBitCap L.q+((L.N+1)+(L.N+1)*L.N*L.N+1+L.N*L.N*L.N)*(6+(L.N+2)*(3*((L.N+1)*L.N)+6))+1
  omega

#print axioms flatMap_length_le
#print axioms pathCNF_count
#print axioms pathCNF_clause_bound
#print axioms literal_size
#print axioms clause_size_bound
#print axioms pathCNF_bits
#print axioms code_bits
#print axioms joined_bound
end
end PaperI.HardNative
