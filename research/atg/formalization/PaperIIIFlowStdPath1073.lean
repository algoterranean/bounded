import PaperIIIFlowStdAugment1073

namespace PaperIII.GraphCert.FlowStd
open scoped BigOperators
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 1500000

def untouched {m:Nat}(f:Nat→Fin m)(k:Nat)(u v:Fin m):Prop:=
  ∀ j < k,¬(u=f j∧v=f (j+1))∧¬(u=f (j+1)∧v=f j)

theorem next_untouched {m:Nat}(f:Nat→Fin m)(k l:Nat)(hk:k<l)
    (hinj:∀ i j,i≤l→j≤l→f i=f j→i=j):
    untouched f k (f k) (f (k+1)) ∧ untouched f k (f (k+1)) (f k):=by
  constructor <;> intro j hj <;> constructor <;> rintro ⟨h1,h2⟩
  · have h:=hinj k j (by omega) (by omega) h1
    omega
  · have h:=hinj (k+1) j (by omega) (by omega) h2
    omega
  · have h:=hinj (k+1) j (by omega) (by omega) h1
    omega
  · have h:=hinj k j (by omega) (by omega) h2
    omega

theorem path_augment_prefix {m:Nat}(E F:Rel m)(s t:Fin m)(l:Nat)(f:Nat→Fin m)
    (hw:StdWalk (residual E F) s t l f)
    (hinj:∀ i j,i≤l→j≤l→f i=f j→i=j)(hs:support E F):
    ∀ k≤l,∃ G:Rel m,support E G∧
      (∀ u,divg G u=divg F u+delta u s-delta u (f k))∧
      (∀ u v,untouched f k u v→(G u v↔F u v)):=by
  intro k hk
  induction k with
  | zero=>
    refine ⟨F,hs,?_,fun _ _ _=>Iff.rfl⟩
    intro u
    rw [hw.1]
    omega
  | succ k ih=>
    obtain ⟨G,hG,hdiv,hkeep⟩:=ih (by omega)
    let a:=f k
    let b:=f (k+1)
    have hu:=next_untouched f k l (by omega) hinj
    have hga:G a b↔F a b:=hkeep _ _ hu.1
    have hgb:G b a↔F b a:=hkeep _ _ hu.2
    have hr:residual E G a b:=by
      rw [residual,hga,hgb]
      exact hw.2.2 k (by omega)
    refine ⟨flip E G a b,flip_support E G a b hG,?_,?_⟩
    · intro u
      rw [flip_divg E G a b u hr,hdiv]
      change divg F u+delta u s-delta u a+delta u a-delta u b=divg F u+delta u s-delta u b
      omega
    · intro u v h
      have hh:=h k (by omega)
      exact (flip_other E G a b u v hh.1 hh.2).trans (hkeep _ _ (fun j hj=>h j (by omega)))

theorem path_augment {m:Nat}(E F:Rel m)(s t:Fin m)
    (hs:support E F)(hr:StdReach (residual E F) s t):
    ∃ G:Rel m,support E G∧∀ u,divg G u=divg F u+delta u s-delta u t:=by
  obtain ⟨l,f,_,hw,hinj⟩:=std_simple_walk hr
  obtain ⟨G,hG,hdiv,_⟩:=path_augment_prefix E F s t l f hw hinj hs l (Nat.le_refl _)
  exact ⟨G,hG,fun u=>by simpa only [hw.2.1] using hdiv u⟩

#print axioms next_untouched
#print axioms path_augment_prefix
#print axioms path_augment
end
end PaperIII.GraphCert.FlowStd
