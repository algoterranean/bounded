import NativeERSound2537
namespace D2570
open NativeERSound2537

def index (p:Lit):Nat:=2*p.1+(if p.2 then 1 else 0)
def opposite (j:Nat):Nat:=if j%2=0 then j+1 else j-1
def clauseMask : Clause → Nat
  | [] => 0
  | p::ps => 2^(index p) ||| clauseMask ps

theorem index_injective {p q:Lit}(h:index p=index q):p=q:=by
  obtain ⟨a,b⟩:=p
  obtain ⟨c,d⟩:=q
  cases b <;> cases d <;> simp [index] at h ⊢ <;> omega

theorem index_onto (j:Nat):index (j/2, j%2==1)=j:=by
  unfold index
  rcases Nat.mod_two_eq_zero_or_one j with h|h <;> simp [h] <;> omega

theorem index_flip (p:Lit):index (flip p)=opposite (index p):=by
  obtain ⟨a,b⟩:=p
  cases b <;> simp [index,NativeERSound2537.flip,opposite] <;> omega

theorem clauseMask_bit (C:Clause)(j:Nat):
  (clauseMask C).testBit j=true ↔ ∃ p∈C,index p=j := by
  induction C with
  | nil=>simp [clauseMask]
  | cons p C ih=>
    simp only [clauseMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · intro h;rcases h with h|h
      · exact ⟨p,Or.inl rfl,h⟩
      · obtain ⟨q,hq,he⟩:=h;exact ⟨q,Or.inr hq,he⟩
    · rintro ⟨q,hq,he⟩
      rcases hq with rfl|hq
      · exact Or.inl he
      · exact Or.inr ⟨q,hq,he⟩

theorem mask_literal (C:Clause)(p:Lit):
  (clauseMask C).testBit (index p)=true ↔ p∈C := by
  rw [clauseMask_bit]
  constructor
  · rintro ⟨q,hq,he⟩
    exact (index_injective he) ▸ hq
  · intro h;exact ⟨p,h,rfl⟩

theorem mask_same (A C:Clause):clauseMask A=clauseMask C ↔ same A C=true:=by
  constructor
  · intro h
    simp only [same,subset,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
    constructor
    · intro p hp;exact (mask_literal C p).mp (h ▸ (mask_literal A p).mpr hp)
    · intro p hp;exact (mask_literal A p).mp (h.symm ▸ (mask_literal C p).mpr hp)
  · intro h
    have H: (∀ p∈A,p∈C) ∧ (∀ p∈C,p∈A):=by
      simpa [same,subset,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] using h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Bool.eq_iff_iff,clauseMask_bit,clauseMask_bit]
    constructor
    · rintro ⟨p,hp,he⟩;exact ⟨p,H.1 p hp,he⟩
    · rintro ⟨p,hp,he⟩;exact ⟨p,H.2 p hp,he⟩

theorem mask_resolve (A B:Clause)(p:Lit)(j:Nat):
  (clauseMask (resolve A B p)).testBit j=true ↔
    (j≠index p ∧ (clauseMask A).testBit j=true) ∨
    (j≠opposite (index p) ∧ (clauseMask B).testBit j=true) :=by
  simp only [clauseMask_bit,resolve,List.mem_append,List.mem_filter,bne_iff_ne]
  rw [←index_flip]
  constructor
  · rintro ⟨q,hq,he⟩
    rcases hq with ⟨ha,hne⟩|⟨hb,hne⟩
    · left;exact ⟨fun hj=>hne (index_injective (he.trans hj)),q,ha,he⟩
    · right;exact ⟨fun hj=>hne (index_injective (he.trans hj)),q,hb,he⟩
  · rintro (⟨hn,q,hq,he⟩|⟨hn,q,hq,he⟩)
    · exact ⟨q,Or.inl ⟨hq,fun e=>hn (e ▸ he.symm)⟩,he⟩
    · exact ⟨q,Or.inr ⟨hq,fun e=>hn (e ▸ he.symm)⟩,he⟩

theorem mask_subset (A C:Clause):
  subset A C=true ↔ ∀ j,(clauseMask A).testBit j=true → (clauseMask C).testBit j=true :=by
  simp only [subset,List.all_eq_true,List.contains_iff_mem]
  constructor
  · intro h j hj
    obtain ⟨p,hp,he⟩:=(clauseMask_bit A j).mp hj
    exact (clauseMask_bit C j).mpr ⟨p,h p hp,he⟩
  · intro h p hp
    exact (mask_literal C p).mp (h (index p) ((mask_literal A p).mpr hp))

theorem mask_taut (C:Clause):
  C.any (fun p=>C.contains (flip p))=true ↔
    ∃ j,(clauseMask C).testBit j=true ∧ (clauseMask C).testBit (opposite j)=true :=by
  simp only [List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨p,hp,hq⟩
    refine ⟨index p,(mask_literal C p).mpr hp,?_⟩
    rw [←index_flip];exact (mask_literal C _).mpr hq
  · rintro ⟨j,hp,hq⟩
    obtain ⟨p,hp',he⟩:=(clauseMask_bit C j).mp hp
    rw [←he,←index_flip] at hq
    exact ⟨p,hp',(mask_literal C _).mp hq⟩

theorem mask_bound {C:Clause}{w:Nat} (H:∀ p∈C,index p<w):
  clauseMask C<2^w:=by
  induction C with
  | nil=>exact Nat.two_pow_pos _
  | cons p C ih=>
    unfold clauseMask
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide) (H p (by simp)))
      (ih (fun q hq=>H q (by simp [hq])))

-- Exact old native resolution acceptance, including literal range (not
-- discarded merely because the set operation succeeds).
theorem native_resolution_mask (n:Nat)(db:List Clause)(i j:Nat)(p:Lit)(C:Clause):
  step (n,db) (.resolution i j p C)=some (n,db++[C]) ↔
    ∃ A B, db[i]?=some A ∧ db[j]?=some B ∧
      (clauseMask A).testBit (index p)=true ∧
      (clauseMask B).testBit (opposite (index p))=true ∧
      (∀ k,(clauseMask C).testBit k=true ↔
        (k≠index p ∧ (clauseMask A).testBit k=true) ∨
        (k≠opposite (index p) ∧ (clauseMask B).testBit k=true)) ∧
      bounded n C=true :=by
  cases hA:db[i]? with
  | none=>simp [step,hA]
  | some A=>
    cases hB:db[j]? with
    | none=>simp [step,hA,hB]
    | some B=>
      have hA' : A.contains p=true ↔ (clauseMask A).testBit (index p)=true := by
        rw [List.contains_iff_mem,mask_literal]
      have hB' : B.contains (flip p)=true ↔ (clauseMask B).testBit (opposite (index p))=true :=by
        rw [←index_flip,List.contains_iff_mem,mask_literal]
      have hC : same (resolve A B p) C=true ↔
        (∀ k,(clauseMask C).testBit k=true ↔
          (k≠index p ∧ (clauseMask A).testBit k=true) ∨
          (k≠opposite (index p) ∧ (clauseMask B).testBit k=true)) :=by
        rw [←mask_same]
        constructor
        · intro h k;rw [←h];exact mask_resolve _ _ _ _
        · intro h
          apply Nat.eq_of_testBit_eq
          intro k
          exact Bool.eq_iff_iff.mpr ((mask_resolve _ _ _ _).trans (h k).symm)
      simp [step,hA,hB,Bool.and_eq_true,and_assoc,hC]
      rw [←mask_literal A p,←mask_literal B (flip p),index_flip]

#print axioms clauseMask_bit
#print axioms mask_literal
#print axioms index_flip
#print axioms mask_same
#print axioms mask_resolve
#print axioms mask_subset
#print axioms mask_taut
#print axioms mask_bound
#print axioms native_resolution_mask
end D2570
