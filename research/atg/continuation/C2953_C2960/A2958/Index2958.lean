import Std
namespace A2958

def total (A B M:Nat) := A+B*M
def oldIndex {A B M:Nat} (i:Fin A) : Fin (total A B M) :=
  ⟨i.val,by unfold total; have:=i.isLt;omega⟩
def growIndex {A B M:Nat} (s:Fin B) (j:Fin M) : Fin (total A B M) :=
  ⟨A+s.val*M+j.val,by
    unfold total
    have h:=Nat.mul_le_mul_right M (show s.val+1≤B by have:=s.isLt;omega)
    rw [Nat.add_mul,Nat.one_mul] at h
    have:=j.isLt
    omega⟩

def decode {A B M:Nat} (q:Fin (total A B M)) (hm:0<M) : Fin A ⊕ (Fin B × Fin M) :=
  if h:q.val<A then .inl ⟨q.val,h⟩
  else .inr (⟨(q.val-A)/M,by
      apply (Nat.div_lt_iff_lt_mul hm).mpr
      have hq:=q.isLt
      unfold total at hq
      omega⟩,⟨(q.val-A)%M,Nat.mod_lt _ hm⟩)

theorem decode_old {A B M:Nat} (hm:0<M) (i:Fin A) :
    decode (oldIndex (B:=B) (M:=M) i) hm = .inl i := by
  simp [decode,oldIndex,i.isLt]

theorem decode_grow {A B M:Nat} (hm:0<M) (s:Fin B) (j:Fin M) :
    decode (growIndex (A:=A) s j) hm = .inr (s,j) := by
  have hd : (A+s.val*M+j.val-A)/M=s.val := by
    rw [show A+s.val*M+j.val-A=j.val+s.val*M by omega,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have hr : (A+s.val*M+j.val-A)%M=j.val := by
    rw [show A+s.val*M+j.val-A=j.val+s.val*M by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  simp only [decode,growIndex,dif_neg (show ¬A+s.val*M+j.val<A by omega)]
  exact congrArg Sum.inr (Prod.ext (Fin.ext hd) (Fin.ext hr))

#print axioms decode_old
#print axioms decode_grow
end A2958
