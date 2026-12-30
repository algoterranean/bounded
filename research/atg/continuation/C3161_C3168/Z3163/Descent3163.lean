import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace ATG.Descent3163

-- A nonzero rank-one diagonal has exactly one nonzero diagonal entry.
theorem rankOneDiagonal {K I : Type*} [Field K] (x y : I→K)
    (off : ∀ i j, i≠j → x i*y j=0) (i : I) (hi : x i*y i≠0) :
    ∀ j, j≠i → x j=0 ∧ y j=0 := by
  intro j hj
  have hx : x i≠0 := fun h=> hi (by rw [h,zero_mul])
  have hy : y i≠0 := fun h=> hi (by rw [h,mul_zero])
  exact ⟨(mul_eq_zero.mp (off j i hj)).resolve_right hy,
    (mul_eq_zero.mp (off i j (Ne.symm hj))).resolve_left hx⟩

-- A normalized nonzero outer-product line determines both normalized
-- vectors. Outer products on the same nonzero line are equal after
-- chosen independently normalized pivots; no scalar ambiguity.
theorem normalizedOuter {K I J : Type*} [Field K] (u u' : I→K) (v v' : J→K)
    (i:I)(j:J)(hu:u i=1)(hv:v j=1)(hu':u' i=1)(hv':v' j=1)
    (c:K)(h:∀ k l,u k*v l=c*(u' k*v' l)) :
    c=1 ∧ u=u' ∧ v=v' := by
  have hc:=h i j
  rw [hu,hv,hu',hv'] at hc
  simp at hc
  subst c
  refine ⟨rfl,?_,?_⟩
  · funext k
    simpa [hv,hv'] using h k j
  · funext l
    simpa [hu,hu'] using h i l

section
variable {K : Type*} [Field K] [CharP K 2]

def orbitQ (a u v:K):K := (a+1)*u+a*v
def orbitP (u v:K):K := u+v

theorem orbitCoords (a u v:K) :
    orbitQ a u v + a*orbitP u v=u ∧
    orbitQ a u v + (a+1)*orbitP u v=v := by
  have h2:(2:K)=0:=CharP.cast_eq_zero K 2
  constructor <;> simp [orbitQ,orbitP]
  · linear_combination a*(u+v)*h2
  · linear_combination ((a+1)*u+a*v)*h2

theorem orbitBinary (a u v:K)(ha:a*a=a+1)(hu:u*u=v)(hv:v*v=u):
    orbitP u v*orbitP u v=orbitP u v ∧ orbitQ a u v*orbitQ a u v=orbitQ a u v := by
  have h2:(2:K)=0:=CharP.cast_eq_zero K 2
  have hb:(a+1)*(a+1)=a:=by linear_combination ha+(a+1)*h2
  constructor
  · simp [orbitP]
    linear_combination hu+hv+u*v*h2
  · simp [orbitQ]
    calc
      ((a+1)*u+a*v)*((a+1)*u+a*v) = (a+1)*(a+1)*(u*u)+a*a*(v*v) := by
        linear_combination (a+1)*a*u*v*h2
      _ = (a+1)*u+a*v := by rw [hu,hv,ha,hb];ring

-- Trace-coordinate multiplication on a paired orbit, directly in the
-- original factor coordinates, without constructing a closure field.
def ev (a:K)(p:K×K):K:=p.1+a*p.2
def quadMul (p q:K×K):K×K := (p.1*q.1+p.2*q.2,p.1*q.2+p.2*q.1+p.2*q.2)
theorem evMul (a:K)(ha:a*a=a+1)(p q:K×K):
    ev a p*ev a q=ev a (quadMul p q) := by
  simp [ev,quadMul];linear_combination p.2*q.2*ha

theorem tracePair (a:K)(ha:a*a=a+1)(p:K×K):
    ev a p + ev (a+1) p=p.2 ∧
    a*ev a p+(a+1)*ev (a+1) p=p.1+p.2 := by
  have h2:(2:K)=0:=CharP.cast_eq_zero K 2
  constructor <;> simp [ev]
  · linear_combination (p.1+a*p.2)*h2
  · linear_combination (a*p.1+(a*a+a)*p.2)*h2

theorem traceToMult (a:K)(ha:a*a=a+1)(p q:K×K):
    let c0:=ev a p*ev a q
    let c1:=ev (a+1) p*ev (a+1) q
    let x:=c0+c1
    let y:=a*c0+(a+1)*c1
    (x+y,x)=quadMul p q := by
  have h2:(2:K)=0:=CharP.cast_eq_zero K 2
  have hb:(a+1)*(a+1)=(a+1)+1:=by linear_combination ha+a*h2
  dsimp
  rw [evMul a ha p q, evMul (a+1) hb p q]
  obtain ⟨h₀,h₁⟩:=tracePair a ha (quadMul p q)
  apply Prod.ext
  · rw [h₀,h₁]
    linear_combination (quadMul p q).2*h2
  · exact h₀
end
#print axioms rankOneDiagonal
#print axioms normalizedOuter
#print axioms orbitCoords
#print axioms orbitBinary
#print axioms evMul
#print axioms tracePair
#print axioms traceToMult
end ATG.Descent3163
