import PaperIVExprProgram1089

namespace ATG.PaperIVExprProgram1089
open ATG.PaperIVVerifier1088 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080

structure Forest (n:Nat) where
  gates:Nat
  G:Program n gates
  outs:List (Output n gates)

def forest {n:Nat} : List (Expr (Fin n))→Forest n
  | []=>⟨0,emptyProgram n,[]⟩
  | f::fs=>
    let A:=compile f
    let B:=forest fs
    ⟨A.gates+B.gates,appendProgram A.G B.G Sum.inl,
      oldOutput B.gates A.out :: B.outs.map (newOutput Sum.inl)⟩

theorem forest_length {n:Nat} (fs:List (Expr (Fin n))) : (forest fs).outs.length=fs.length := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>simp [forest,ih]

theorem forest_exact {n:Nat} (fs:List (Expr (Fin n))) (a:Fin n→Bool) :
    (forest fs).outs.map (outValue (forest fs).G a)=fs.map (Expr.eval a) := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>
    let A:=compile f
    let B:=forest fs
    change (oldOutput B.gates A.out :: B.outs.map (newOutput Sum.inl)).map
      (outValue (appendProgram A.G B.G Sum.inl) a)=_
    simp only [List.map_cons,List.map_map]
    congr 1
    · exact (append_output_old A.G B.G Sum.inl true a A.out).trans (compile_exact f a)
    · rw [←ih]
      congr 1
      funext o
      exact append_output_new A.G B.G Sum.inl true a o

theorem forest_size {n:Nat} (fs:List (Expr (Fin n))) :
    (forest fs).gates≤4*(fs.map Expr.size).sum := by
  induction fs with
  | nil=>simp [forest]
  | cons f fs ih=>
    have hh:=compile_size f
    simp [forest,Nat.mul_add]
    omega

structure Family (n m:Nat) where
  gates:Nat
  G:Program n gates
  out:Fin m→Output n gates

def compileFamily {n m:Nat} (f:Fin m→Expr (Fin n)) : Family n m :=
  let C:=forest (List.ofFn f)
  ⟨C.gates,C.G,fun i=>C.outs[i.val]'(by rw [forest_length,List.length_ofFn];exact i.isLt)⟩

theorem family_exact {n m:Nat} (f:Fin m→Expr (Fin n)) (a:Fin n→Bool) (i:Fin m) :
    outValue (compileFamily f).G a ((compileFamily f).out i)=(f i).eval a := by
  let C:=forest (List.ofFn f)
  have he:=forest_exact (List.ofFn f) a
  have hh:=congrArg (fun l:List Bool=>l[i.val]?) he
  change (C.outs.map (outValue C.G a))[i.val]?=((List.ofFn f).map (Expr.eval a))[i.val]? at hh
  have hlen:C.outs.length=m:=by rw [forest_length,List.length_ofFn]
  have hi:i.val<C.outs.length:=by rw [hlen];exact i.isLt
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_ofFn,dif_pos i.isLt] at hh
  exact Option.some.inj hh

theorem family_size {n m:Nat} (f:Fin m→Expr (Fin n)) (N:Nat) (h:∀ i,(f i).size≤N) :
    (compileFamily f).gates≤4*m*N := by
  have hs:(List.ofFn f |>.map Expr.size).sum≤m*N := by
    have hh (xs:List (Expr (Fin n))) (hx:∀ e∈xs,e.size≤N) :
        (xs.map Expr.size).sum≤xs.length*N := by
      induction xs with
      | nil=>simp
      | cons e es ih=>
        have he:=hx e (List.mem_cons_self)
        have ht:=ih (fun g hg=>hx g (List.mem_cons_of_mem _ hg))
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
    have h0:=hh (List.ofFn f) (fun e he=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he;exact h i)
    simpa using h0
  exact (forest_size (List.ofFn f)).trans (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hs)

end ATG.PaperIVExprProgram1089
