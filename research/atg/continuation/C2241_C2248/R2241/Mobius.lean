import Std
namespace R2241

-- Number of lines in an h-dimensional F_p vector space: recurrence
-- follows by summing the geometric series. Actual vector-space counting
-- is mathematical; the precise modular cancellation is checked here.
def lines (p:Nat):Nat→Nat
| 0=>0
| h+1=>1+p*lines p h

theorem line_remainder (p:Nat)(hp:1<p)(h:Nat):
    lines p (h+1)%p=1 := by
  simp only [lines,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero]
  rw [Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hp]

theorem line_geometric (p h:Nat)(hp:1<p):
    (p-1)*lines p h+1=p^h :=by
  induction h with
  | zero=>simp [lines]
  | succ h ih=>
    simp only [lines,Nat.mul_add,Nat.mul_one,Nat.pow_succ]
    have hp':p-1+1=p:=by omega
    have hh : (p-1)*(p*lines p h)=p*((p-1)*lines p h):=by
      rw [←Nat.mul_assoc,Nat.mul_comm (p-1) p,Nat.mul_assoc]
    rw [hh]
    calc
      p-1+p*((p-1)*lines p h)+1=p*((p-1)*lines p h+1):=by
        rw [Nat.mul_add,Nat.mul_one]; omega
      _=p^h*p:=by rw [ih,Nat.mul_comm]

def nontriv (h:Nat):Nat:=if h=0 then 1 else 0
theorem line_disjoint_field (p h:Nat)(hp:1<p):
    ((1:Int)-(lines p h:Int))%(p:Int) = nontriv h :=by
  cases h with
  | zero=>
    simp [lines,nontriv]
    exact Int.emod_eq_of_lt (by decide) (by omega)
  | succ h=>
    have hr:=line_remainder p hp h
    have hri:((lines p (h+1):Nat):Int)%(p:Int)=1:=by exact_mod_cast hr
    rw [Int.sub_emod,hri,Int.emod_eq_of_lt (by decide : (0:Int)≤1) (by omega : (1:Int)<p)]
    simp [nontriv]

-- Signed q-binomial product coefficient recurrence, with (-) sign absorbed.
-- Starting [1] and multiplying by (1-p^h t) adds shifted scaled rows.
def psum (a:List Int):Int:=a.sum
def padd : List Int→List Int→List Int
| [],b=>b
| a,[]=>a
| x::xs,y::ys=>(x+y)::padd xs ys
theorem sum_padd (a b:List Int):psum (padd a b)=psum a+psum b:=by
  induction a generalizing b with
  | nil=>simp [padd,psum]
  | cons x xs ih=>
    cases b with
    | nil=>simp [padd,psum]
    | cons y ys=>
      simp only [padd,psum,List.sum_cons] at *
      have h:=ih ys
      omega
theorem sum_scale (c:Int)(a:List Int):psum (a.map (c*·))=c*psum a:=by
  induction a with
  | nil=>simp [psum]
  | cons x xs ih=>
    unfold psum at ih ⊢
    simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]
def qcoeff (p:Int):Nat→List Int
| 0=>[1]
| h+1=>padd (qcoeff p h) (0::(qcoeff p h).map ((-(p^h))*·))
theorem qsum_step (p:Int)(h:Nat):psum (qcoeff p (h+1))=(1-p^h)*psum (qcoeff p h):=by
  rw [qcoeff,sum_padd]
  unfold psum at ⊢
  simp only [List.sum_cons,Int.zero_add]
  have hh:=sum_scale (-(p^h)) (qcoeff p h)
  unfold psum at hh
  rw [hh]
  rw [Int.sub_mul,Int.one_mul,Int.neg_mul]
  omega
theorem qsum_zero (p:Int)(h:Nat):psum (qcoeff p (h+1))=0:=by
  induction h with
  | zero=>rw [qsum_step];simp
  | succ h ih=>rw [qsum_step,ih];simp

-- Exact omission of coefficient terms divisible by represented precision.
theorem submodule_weight_cut {α:Type}(ls:List α)(μ:α→Int)(keep:α→Bool)(M:Int)
    (h:∀ a∈ls,keep a=false → M∣μ a):
    ((ls.map μ).sum-((ls.filter keep).map μ).sum)%M=0:=by
  apply Int.emod_eq_zero_of_dvd
  induction ls with
  | nil=>simp
  | cons a ls ih=>
    have hi:=ih (fun b hb h0=>h b (by simp [hb]) h0)
    cases hk:keep a
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,hk,Bool.false_eq_true,if_false]
      have he:=h a (by simp) hk
      have hid : μ a+(ls.map μ).sum-((ls.filter keep).map μ).sum =
          μ a+((ls.map μ).sum-((ls.filter keep).map μ).sum):=by omega
      rw [hid];exact Int.dvd_add he hi
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,hk,if_true]
      have hid:μ a+(ls.map μ).sum-(μ a+((ls.filter keep).map μ).sum)=
          (ls.map μ).sum-((ls.filter keep).map μ).sum :=by omega
      rwa [hid]

-- Concrete binary span-sum injectivity criterion. The two injective
-- local coefficient maps have globally injective sum precisely when
-- their difference images intersect only at zero (proved here sufficient).
theorem binary_overlap_injective {A B T:Type} (z:T)(add:T→T→T)
    (assoc:∀a b c,add (add a b) c=add a (add b c))
    (comm:∀a b,add a b=add b a)
    (zero:∀a,add z a=a)(self:∀a,add a a=z)
    (f:A→T)(g:B→T)(hf:∀a a',f a=f a'→a=a')(hg:∀b b',g b=g b'→b=b')
    (hcross:∀a a' b b',add (f a) (f a')=add (g b) (g b')→add (f a) (f a')=z)
    (a a':A)(b b':B)
    (h:add (f a) (g b)=add (f a') (g b')):a=a'∧b=b' := by
  have hx:add (add (f a) (f a')) (add (g b) (g b'))=z := by
    have hreorder : add (add (f a) (f a')) (add (g b) (g b')) =
        add (add (f a) (g b)) (add (f a') (g b')) := by
      rw [assoc,←assoc (f a') (g b) (g b'),comm (f a') (g b),
        assoc (g b) (f a') (g b'),←assoc]
    rw [hreorder,h,self]
  have heq:∀x y,add x y=z→x=y:=by
    intro x y he
    have h1:add (add x y) y=x:= by rw [assoc,self,comm x z,zero]
    rw [he,zero] at h1
    exact h1.symm
  have he:=heq _ _ hx
  have hz:=hcross _ _ _ _ he
  exact ⟨hf _ _ (heq _ _ hz),hg _ _ (heq _ _ (he.symm.trans hz))⟩

#print axioms line_remainder
#print axioms line_geometric
#print axioms line_disjoint_field
#print axioms sum_padd
#print axioms sum_scale
#print axioms qsum_step
#print axioms qsum_zero
#print axioms submodule_weight_cut
#print axioms binary_overlap_injective
end R2241
