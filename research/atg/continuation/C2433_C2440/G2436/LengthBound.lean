import CompilerReduction
namespace G2436
open ATG.BinaryPVFormation ATG.BinaryPVCut
noncomputable section

def SizeAt (n : Nat) (f : Args n→Nat) (k : Nat) : Prop :=
 ∀ B≥2, ∀ x : Args n,(∀ j,(x j).size≤B) → (f x).size≤B^k


theorem finite_max {n : Nat} (k : Fin n→Nat) : ∃ K,∀ j,k j≤K := by
 exact ⟨∑ j,k j,fun j=>Finset.single_le_sum (f:=k) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)⟩

mutual
theorem code_size_bound : {n : Nat} → (c : Code n) → ∃ k,SizeAt n (evalCode c) k
 | _, .zero => ⟨1,fun B h x hx=>by simp [evalCode]⟩
 | _, .succ => ⟨2,fun B h x hx=>by
   change (x 0+1).size≤B^2
   have h1 := size_succ_bound (x 0)
   have h2 := hx 0
   rw [pow_two]
   have hh := Nat.mul_le_mul_left B h
   omega⟩
 | _, .add => ⟨3,fun B h x hx=>by
   change (x 0+x 1).size≤B^3
   have h1 := size_add_bound (x 0) (x 1)
   have h2 := hx 0
   have h3 := hx 1
   have h4 : B*2≤B^2 := by rw [pow_two];exact Nat.mul_le_mul_left _ h
   have h5 : B^2*2≤B^3 := by rw [pow_succ];exact Nat.mul_le_mul_left _ h
   have h6 : B≤B^2 := by exact (Nat.le_mul_of_pos_right B (by omega) : B≤B*B) |>.trans_eq (pow_two B).symm
   omega⟩
 | _, .mul => ⟨2,fun B h x hx=>by
   change (x 0*x 1).size≤B^2
   have h1 := size_mul_bound (x 0) (x 1)
   have h2 := hx 0
   have h3 := hx 1
   rw [pow_two]
   have hh:=Nat.mul_le_mul_left B h
   omega⟩
 | _, .len => ⟨1,fun B h x hx=>by
   change (x 0).size.size≤B^1
   simpa using (size_self_le (x 0).size).trans (hx 0)⟩
 | _, .msp => ⟨1,fun B h x hx=>by
   change ((x 0)/(2^(x 1))).size≤B^1
   simpa using (Nat.size_le_size (Nat.div_le_self (x 0) (2^(x 1)))).trans (hx 0)⟩
 | _, .smash => ⟨3,fun B h x hx=>by
   change (2^((x 0).size*(x 1).size)).size≤B^3
   rw [Nat.size_pow]
   have h1 := Nat.mul_le_mul (hx 0) (hx 1)
   have h2 : B*B*2≤B^3 := by rw [pow_succ,pow_two];exact Nat.mul_le_mul_left _ h
   have h3 : 1≤B*B := Nat.mul_pos (by omega) (by omega)
   omega⟩
 | _, .notation g h0 h1 b => by
   obtain ⟨k,hk⟩ := code_size_bound b
   exact ⟨k,fun B h x hx=>(Nat.size_le_size (notation_bound g h0 h1 b x)).trans (hk B h x hx)⟩
 | _, .compose t => term_size_bound t
theorem term_size_bound : {n : Nat} → (t : Term n) → ∃ k,SizeAt n (evalTerm t) k
 | _, .var j => ⟨1,fun B _ x hx=>by simpa [evalTerm] using hx j⟩
 | _, .app c ts => by
   obtain ⟨k,hk⟩ := code_size_bound c
   choose l hl using fun j=>term_size_bound (ts j)
   obtain ⟨K,hK⟩ := finite_max l
   let K':=K+1
   refine ⟨K'*k,fun B hB x hx=>?_⟩
   have hb : 2≤B^K' := by
     dsimp [K']
     rw [pow_succ]
     have hpos:0<B^K := Nat.pow_pos (by omega)
     exact hB.trans (Nat.le_mul_of_pos_left _ hpos)
   have hs : ∀ j,(evalTerm (ts j) x).size≤B^K' :=
     fun j=>(hl j B hB x hx).trans (Nat.pow_le_pow_right (by omega) ((hK j).trans (by omega)))
   change (evalCode c (fun j=>evalTerm (ts j) x)).size≤B^(K'*k)
   rw [Nat.pow_mul]
   exact hk _ hb _ hs
end

/-- A concrete fixed polynomial bit bound for every accepted numeric
witness of a formed bounded checker. The parameter B may be any
available physical word length plus two that dominates all component
bit lengths. -/
theorem accepted_length_bound {n} (W : Term n) (q : Term (n+1))
 (hb : ∀ x w,evalTerm q (push w x)=1→w<evalTerm W x) :
 ∃ k,∀ L x w,(∀ j,(x j).size≤L) → evalTerm q (push w x)=1 → w.size≤(L+2)^k := by
 obtain ⟨k,hk⟩:=term_size_bound W
 refine ⟨k,fun L x w hX hq=>?_⟩
 exact (Nat.size_le_size (hb x w hq).le).trans (hk _ (by omega) x
   (fun j=>(hX j).trans (by omega)))

#print axioms code_size_bound
#print axioms term_size_bound
#print axioms accepted_length_bound
end
end G2436
