import PACong2525
namespace ATG.PAResearch.L2525
open PNP.Meta.PA ATG.PAResearch.L2517
variable (A : Arithmetic)

def Coprime (m n:A.α) : Prop :=
  ∃ u v,A.mul u m=A.succ (A.mul v n)∨A.mul v n=A.succ (A.mul u m)

def modAt (b i:A.α) : A.α := A.succ (A.mul (A.succ i) b)

theorem one_mul (C:Core A) (x:A.α) : A.mul (oneA A) x=x := by
  change A.mul (A.succ A.zero) x=x
  rw [mul_comm A C,mul_one A C]

theorem succ_add_one (C:Core A) (x:A.α) : A.succ x=A.add x (oneA A) :=
  (add_one A C x).symm

theorem cop_one (C:Core A) (m:A.α) : Coprime A (oneA A) m := by
  refine ⟨oneA A,A.zero,Or.inl ?_⟩
  rw [one_mul A C,zero_mul A C]
  rfl

theorem neg_inverse (C:Core A) (n a u:A.α) (hn:ltP A A.zero n)
    (h:Cong A C n (A.add (A.mul u a) (oneA A)) A.zero) :
    ∃ v,Cong A C n (A.mul v a) (oneA A) := by
  obtain ⟨w,hw⟩:=show ltP A A.zero n from hn
  rw [zero_add A C] at hw
  refine ⟨A.mul w u,?_⟩
  apply cong_cancel A C n _ _ (A.mul u a) hn
  have he : A.add (A.mul (A.mul w u) a) (A.mul u a)=A.mul n (A.mul u a) := by
    rw [←hw,succ_add_one A C,add_mul A C,one_mul A C,mul_assoc A C]
  rw [he,add_comm A C (oneA A)]
  exact (mod_mul_zero A C _ _ hn).trans h.symm

theorem inverse_of_cop (C:Core A) (m n:A.α) (hn:ltP A A.zero n)
    (h:Coprime A m n) : ∃ u,Cong A C n (A.mul u m) (oneA A) := by
  obtain ⟨u,v,h⟩:=h
  rcases h with h|h
  · refine ⟨u,?_⟩
    rw [h,succ_add_one A C]
    have hh:Cong A C n (A.mul v n) A.zero := by
      rw [mul_comm A C v n]
      exact mod_mul_zero A C _ _ hn
    have he:=cong_add A C n _ _ (oneA A) (oneA A) hn hh rfl
    simpa only [zero_add A C] using he
  · have he:Cong A C n (A.add (A.mul u m) (oneA A)) A.zero := by
      rw [←succ_add_one A C,←h,mul_comm A C v n]
      exact mod_mul_zero A C _ _ hn
    exact neg_inverse A C n m u hn he

theorem cop_of_inverse (C:Core A) (m n u:A.α) (hn:ltP A A.zero n)
    (h:Cong A C n (A.mul u m) (oneA A)) : Coprime A m n := by
  have hle:leP A (oneA A) n:=one_le_of_pos A C n hn
  rcases (le_lt_or_eq A C _ _).mp hle with hc|hc
  · unfold Cong at h
    rw [rem_self A C _ _ hn hc] at h
    have hh: (∃ q,A.mul u m=A.add (A.mul n q) (oneA A))∧ltP A (oneA A) n :=
      (remainder_unique A C _ _ _ hn).mpr h.symm
    obtain ⟨⟨q,hq⟩,_⟩:=hh
    refine ⟨u,q,Or.inl ?_⟩
    rw [hq,succ_add_one A C,mul_comm A C n q]
  · subst n
    refine ⟨A.zero,oneA A,Or.inr ?_⟩
    rw [zero_mul A C,one_mul A C]
    rfl

theorem inverse_product (C:Core A) (n a b u v:A.α) (hn:ltP A A.zero n)
    (ha:Cong A C n (A.mul u a) (oneA A))
    (hb:Cong A C n (A.mul v b) (oneA A)):
    Cong A C n (A.mul (A.mul u v) (A.mul a b)) (oneA A) := by
  have hh:=cong_mul A C n _ _ _ _ hn ha hb
  rw [one_mul A C] at hh
  have he : A.mul (A.mul u v) (A.mul a b)=A.mul (A.mul u a) (A.mul v b) := by
    rw [mul_assoc A C,mul_assoc A C,←mul_assoc A C v a b,mul_comm A C v a,mul_assoc A C a v b]
  rwa [he]

theorem cop_mul (C:Core A) (a b c:A.α) (hc:ltP A A.zero c)
    (ha:Coprime A a c) (hb:Coprime A b c) : Coprime A (A.mul a b) c := by
  obtain ⟨u,hu⟩:=inverse_of_cop A C _ _ hc ha
  obtain ⟨v,hv⟩:=inverse_of_cop A C _ _ hc hb
  exact cop_of_inverse A C _ _ _ hc (inverse_product A C _ _ _ _ _ hc hu hv)

theorem crt2 (C:Core A) (m n r s:A.α) (hm:ltP A A.zero m) (hn:ltP A A.zero n)
    (hc:Coprime A m n) :
    ∃ z,Cong A C m z r∧Cong A C n z s := by
  obtain ⟨u,hu⟩:=inverse_of_cop A C m n hn hc
  obtain ⟨w,hw⟩:=show ltP A A.zero n from hn
  rw [zero_add A C] at hw
  let t:=A.add s (A.mul w r)
  let z:=A.add r (A.mul (A.mul u m) t)
  refine ⟨z,?_,?_⟩
  · have hz : A.mul (A.mul u m) t=A.mul m (A.mul u t) := by
      rw [mul_comm A C u m,mul_assoc A C]
    have hh:Cong A C m (A.mul (A.mul u m) t) A.zero := by
      rw [hz]; exact mod_mul_zero A C _ _ hm
    have he:=cong_add A C m r r _ A.zero hm rfl hh
    simpa only [C.add0] using he
  · have hh:=cong_mul A C n _ _ t t hn hu rfl
    rw [one_mul A C] at hh
    have he:=cong_add A C n r r _ _ hn rfl hh
    change Cong A C n z (A.add r t) at he
    have hz : A.add r t=A.add s (A.mul n r) := by
      unfold t
      rw [←hw,succ_add_one A C,add_mul A C,one_mul A C]
      rw [←add_assoc A C r s _,add_comm A C r s,add_assoc A C s r _,add_comm A C r (A.mul w r)]
    have hm':=cong_add A C n s s (A.mul n r) A.zero hn rfl (mod_mul_zero A C _ _ hn)
    rw [hz] at he
    rw [C.add0] at hm'
    exact he.trans hm'

theorem modAt_add (C:Core A) (b i d:A.α) :
    modAt A b (A.add i d)=A.add (modAt A b i) (A.mul d b) := by
  unfold modAt
  have he : A.succ (A.add i d)=A.add (A.succ i) d := by
    rw [succ_add_one A C,succ_add_one A C,add_assoc A C,add_comm A C d (oneA A),←add_assoc A C]
  rw [he,add_mul A C,succ_add_one A C,succ_add_one A C,add_assoc A C,
    add_comm A C (A.mul d b) (oneA A),←add_assoc A C]
  rw [succ_add_one A C]

theorem moduli_cop (C:Core A) (b i j d:A.α)
    (he:A.add i d=j) (hd:∃ q,b=A.mul d q) :
    Coprime A (modAt A b i) (modAt A b j) := by
  let m:=modAt A b j
  have hm:ltP A A.zero m:=succ_pos A C _
  have hc:Coprime A b m:=by
    refine ⟨A.succ j,oneA A,Or.inr ?_⟩
    rw [one_mul A C]
    rfl
  obtain ⟨u,hu⟩:=inverse_of_cop A C b m hm hc
  obtain ⟨q,hq⟩:=hd
  have hdInv:Cong A C m (A.mul (A.mul u q) d) (oneA A) := by
    rw [mul_assoc A C,mul_comm A C q d,←hq]
    exact hu
  let w:=A.mul (A.mul u q) u
  have hdb:Cong A C m (A.mul w (A.mul d b)) (oneA A) :=
    inverse_product A C m d b (A.mul u q) u hm hdInv hu
  have heq:A.add (modAt A b i) (A.mul d b)=m := by
    change _=modAt A b j
    rw [←he,modAt_add A C]
  have hzero:Cong A C m (A.add (A.mul w (modAt A b i)) (A.mul w (A.mul d b))) A.zero := by
    rw [←mul_add A C,heq,mul_comm A C w m]
    exact mod_mul_zero A C _ _ hm
  have hone:=cong_add A C m (A.mul w (modAt A b i)) _ _ _ hm rfl hdb
  have hneg:Cong A C m (A.add (A.mul w (modAt A b i)) (oneA A)) A.zero :=
    hone.symm.trans hzero
  obtain ⟨v,hv⟩:=neg_inverse A C m (modAt A b i) w hm hneg
  exact cop_of_inverse A C _ _ _ hm hv

#print axioms inverse_of_cop
#print axioms cop_of_inverse
#print axioms cop_mul
#print axioms crt2
#print axioms moduli_cop
end ATG.PAResearch.L2525
