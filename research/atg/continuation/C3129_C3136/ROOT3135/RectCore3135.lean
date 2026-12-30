import Basis3127
namespace ATG.RectCore3135
open ATG.Basis3127
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {R A B C A' B' C' K : Type*} [CommRing R] [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C'] [Fintype K]

def R1 (U:A'→A→R)(T:A→B→C→R)(i:A')(j:B)(h:C):R := ∑ a,U i a*T a j h
def R2 (V:B'→B→R)(T:A→B→C→R)(i:A)(j:B')(h:C):R := ∑ b,V j b*T i b h
def R3 (W:C'→C→R)(T:A→B→C→R)(i:A)(j:B)(h:C'):R := ∑ c,W h c*T i j c

def restrict (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)(T:A→B→C→R) :=
  R3 W (R2 V (R1 U T))

theorem cp_rect1 (U:A'→A→R)(x:K→A→R)(y:K→B→R)(z:K→C→R):
    cp (fun l=>lin U (x l)) y z=R1 U (cp x y z) := by
  funext i j h
  simp only [cp,R1,lin,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem cp_rect2 (V:B'→B→R)(x:K→A→R)(y:K→B→R)(z:K→C→R):
    cp x (fun l=>lin V (y l)) z=R2 V (cp x y z) := by
  funext i j h
  simp only [cp,R2,lin,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem cp_rect3 (W:C'→C→R)(x:K→A→R)(y:K→B→R)(z:K→C→R):
    cp x y (fun l=>lin W (z l))=R3 W (cp x y z) := by
  funext i j h
  simp only [cp,R3,lin,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem cp_restrict (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)
    (x:K→A→R)(y:K→B→R)(z:K→C→R):
    cp (fun l=>lin U (x l)) (fun l=>lin V (y l)) (fun l=>lin W (z l))=
      restrict U V W (cp x y z) := by
  rw [cp_rect3,cp_rect2,cp_rect1]
  rfl

theorem restrict_sub (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)
    (S T:A→B→C→R):
    restrict U V W (fun i j h=>S i j h-T i j h)=
      fun i j h=>restrict U V W S i j h-restrict U V W T i j h := by
  funext i j h
  simp [restrict,R1,R2,R3,mul_sub,Finset.sum_sub_distrib]

def rx (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)(s:F R A B C K):
    F R A' B' C' K :=
  ⟨fun l=>lin U (s.x l),fun l=>lin V (s.y l),fun l=>lin W (s.z l)⟩

theorem eq_coord_rect (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)
    (T:A→B→C→R)(s:F R A B C K):
    ce (restrict U V W T) (rx U V W s)=restrict U V W (ce T s) := by
  unfold ce
  change (fun i j h=>restrict U V W T i j h-
    cp (fun l=>lin U (s.x l)) (fun l=>lin V (s.y l)) (fun l=>lin W (s.z l)) i j h)=_
  rw [cp_restrict,restrict_sub]

theorem eq_bool_rect (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)
    (s:F R A B C K)(h2:(2:R)=0)
    (hu:∀ i j,U i j*U i j=U i j)(hv:∀ i j,V i j*V i j=V i j)
    (hw:∀ i j,W i j*W i j=W i j):
    be (rx U V W s)=rx U V W (be s) := by
  cases s with
  | mk x y z =>
    unfold be rx
    have hx : (fun l i=>berr (lin U (x l) i)) = fun l=>lin U (fun j=>berr (x l j)) := by
      funext l; exact bool_eq U (x l) h2 hu
    have hy : (fun l i=>berr (lin V (y l) i)) = fun l=>lin V (fun j=>berr (y l j)) := by
      funext l; exact bool_eq V (y l) h2 hv
    have hz : (fun l i=>berr (lin W (z l) i)) = fun l=>lin W (fun j=>berr (z l j)) := by
      funext l; exact bool_eq W (z l) h2 hw
    rw [hx,hy,hz]

/-- Actual arbitrary rectangular linear restriction: pull back both IPS
    identities and every input array, no inverse or equal dimensions needed. -/
theorem ips_rect_pullback (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)
    (T:A→B→C→R)(P:F R A' B' C' K→(A'→B'→C'→R)→F R A' B' C' K→R)
    (h2:(2:R)=0)(hu:∀ i j,U i j*U i j=U i j)
    (hv:∀ i j,V i j*V i j=V i j)(hw:∀ i j,W i j*W i j=W i j)
    (hp:IPS (restrict U V W T) P):
    IPS T (fun s Y Z=>P (rx U V W s) (restrict U V W Y) (rx U V W Z)) := by
  constructor
  · intro s
    have hy:restrict U V W (fun _ _ _=>0)=fun _ _ _=>0 := by
      funext i j h; simp [restrict,R1,R2,R3]
    have hz:rx U V W (⟨fun _ _=>0,fun _ _=>0,fun _ _=>0⟩:F R A B C K)=
        ⟨fun _ _=>0,fun _ _=>0,fun _ _=>0⟩ := by
      unfold rx lin; simp
    change P (rx U V W s) (restrict U V W (fun _ _ _=>0))
      (rx U V W ⟨fun _ _=>0,fun _ _=>0,fun _ _=>0⟩)=0
    rw [hy,hz]
    exact hp.1 _
  · intro s
    change P (rx U V W s) (restrict U V W (ce T s)) (rx U V W (be s))=1
    rw [←eq_coord_rect U V W T s,←eq_bool_rect U V W s h2 hu hv hw]
    exact hp.2 _

/-- Rank feasibility flows forward under every rectangular map. -/
theorem rank_restrict (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)(T:A→B→C→R)
    (s:F R A B C K)(hs:cp s.x s.y s.z=T):
    ∃ t:F R A' B' C' K,cp t.x t.y t.z=restrict U V W T := by
  refine ⟨rx U V W s,?_⟩
  change cp (fun l=>lin U (s.x l)) (fun l=>lin V (s.y l)) (fun l=>lin W (s.z l))=_
  rw [cp_restrict,hs]

/-- A tensor-specific reconstruction, not global invertibility, suffices
    for exact rank-equivalence with its smaller core. -/
theorem core_rank_iff (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)
    (E:A→A'→R)(J:B→B'→R)(H:C→C'→R)(T:A→B→C→R)
    (hrec:restrict E J H (restrict U V W T)=T):
    (∃ s:F R A B C K,cp s.x s.y s.z=T) ↔
    (∃ t:F R A' B' C' K,cp t.x t.y t.z=restrict U V W T) := by
  constructor
  · rintro ⟨s,hs⟩; exact rank_restrict U V W T s hs
  · rintro ⟨t,ht⟩
    rw [←hrec]
    exact rank_restrict E J H (restrict U V W T) t ht

/-- Two actual maps in different tensor legs commute even when dimensions
    change. These are the slice-space reconstruction identities. -/
theorem R2_R1 (U:A'→A→R)(V:B'→B→R)(T:A→B→C→R):
    R2 V (R1 U T)=R1 U (R2 V T) := by
  funext i j h
  simp only [R1,R2,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem R3_R1 (U:A'→A→R)(W:C'→C→R)(T:A→B→C→R):
    R3 W (R1 U T)=R1 U (R3 W T) := by
  funext i j h
  simp only [R1,R3,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem R3_R2 (V:B'→B→R)(W:C'→C→R)(T:A→B→C→R):
    R3 W (R2 V T)=R2 V (R3 W T) := by
  funext i j h
  simp only [R2,R3,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- If each selected mode column space reconstructs the actual slices,
    their tensor-product core exactly reconstructs T. The matrix basis
    selection is explicit FP in native controls; these are its cut laws. -/
theorem core_reconstruct (U:A'→A→R)(V:B'→B→R)(W:C'→C→R)
    (E:A→A'→R)(J:B→B'→R)(H:C→C'→R)(T:A→B→C→R)
    (ha:R1 E (R1 U T)=T)(hb:R2 J (R2 V T)=T)(hc:R3 H (R3 W T)=T):
    restrict E J H (restrict U V W T)=T := by
  unfold restrict
  rw [←R3_R1 E W,←R2_R1 E V,ha]
  rw [←R3_R2 J W,hb,hc]

#print axioms cp_rect1
#print axioms cp_rect2
#print axioms cp_rect3
#print axioms cp_restrict
#print axioms restrict_sub
#print axioms eq_coord_rect
#print axioms eq_bool_rect
#print axioms ips_rect_pullback
#print axioms rank_restrict
#print axioms core_rank_iff
#print axioms R2_R1
#print axioms R3_R1
#print axioms R3_R2
#print axioms core_reconstruct
end ATG.RectCore3135
