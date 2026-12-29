import Std
namespace R2297
open Lean.Grind

-- Adding x to a dissociated list is possible iff the old subset sums
-- and their x-translate remain disjoint.
def extension {G A:Type} [Add G] (s:A→G) (x:G) : Bool×A→G
 | (false,i)=>s i
 | (true,i)=>s i+x

theorem extension_injective {G A:Type} [AddCommGroup G]
 (s:A→G) (x:G) (h:∀ a b,s a=s b→a=b)
 (hd:∀ a b,s a+x≠s b) :
 ∀ i j,extension s x i=extension s x j→i=j := by
 intro i j e
 obtain ⟨b,i⟩:=i
 obtain ⟨c,j⟩:=j
 cases b <;> cases c
 · simp only [extension] at e
   have hij:=h i j e
   simp [hij]
 · simp only [extension] at e
   exact False.elim (hd j i e.symm)
 · simp only [extension] at e
   exact False.elim (hd i j e)
 · simp only [extension] at e
   have hx : x + -x = 0 := by
     rw [AddCommMonoid.add_comm x (-x), AddCommGroup.neg_add_cancel]
   have e2:s i=s j := by
     calc
       s i = s i+0 := (AddCommMonoid.add_zero _).symm
       _ = s i+(x + -x) := by rw [hx]
       _ = (s i + x) + -x := (AddCommMonoid.add_assoc _ _ _).symm
       _ = (s j + x) + -x := by rw [e]
       _ = s j+(x + -x) := AddCommMonoid.add_assoc _ _ _
       _ = s j := by rw [hx, AddCommMonoid.add_zero]
   have hij:=h i j e2
   simp [hij]

theorem collision_difference {G:Type} [AddCommGroup G] (s t x:G)
 (e:s+x=t) : x=t-s := by
 rw [←e, AddCommGroup.sub_eq_add_neg, AddCommMonoid.add_comm s x,
     AddCommMonoid.add_assoc, AddCommMonoid.add_comm s (-s), AddCommGroup.neg_add_cancel,
     AddCommMonoid.add_zero]

def ss {W:Type} (x:W→Int) : List (Bool×W)→Int
 | []=>0
 | (b,w)::L => (if b then x w else -x w)+ss x L

theorem signed_bound {W:Type} (x:W→Int) (E:Int) (_he:0≤E)
 (L:List (Bool×W)) (h:∀ bw∈L, -E≤ x bw.2 ∧ x bw.2≤E) :
 -(Int.ofNat L.length*E) ≤ ss x L ∧ ss x L ≤ Int.ofNat L.length*E := by
 induction L with
 | nil => simp [ss]
 | cons bw L ih =>
   obtain ⟨b,w⟩:=bw
   have hx:=h (b,w) (by simp)
   have ht:=ih (fun p hp=>h p (by simp [hp]))
   have hx' : -E≤x w ∧ x w≤E := hx
   simp only [List.length_cons, ss]
   have e : Int.ofNat (L.length+1)*E = Int.ofNat L.length*E+E := by
     change ((↑(L.length+1):Int)*E) = (↑L.length:Int)*E+E
     rw [Int.natCast_add]
     simp [Int.add_mul]
   rw [e]
   cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

-- Exact representatives lift the bounded signed sum without reducing
-- rank or rounding coefficients entrywise.
theorem signed_rep {W:Type} (x y k:W→Int) (M:Int)
 (h:∀ w,x w = y w+M*k w) (L:List (Bool×W)) :
 ss x L = ss y L+M*ss k L := by
 induction L with
 | nil => simp [ss]
 | cons bw L ih =>
   obtain ⟨b,w⟩:=bw
   cases b <;> simp only [ss, Bool.false_eq_true, if_false, if_true, h w, ih]
   all_goals grind

theorem bounded_rep {W:Type} (x y k:W→Int) (M E:Int) (he:0≤E)
 (L:List (Bool×W)) (h:∀ w,x w=y w+M*k w)
 (hb:∀ bw∈L,-E≤y bw.2 ∧ y bw.2≤E) :
 ∃ a z:Int,ss x L = a+M*z ∧
    -(Int.ofNat L.length*E)≤a ∧ a≤Int.ofNat L.length*E := by
 exact ⟨ss y L,ss k L,signed_rep x y k M h L,(signed_bound y E he L hb).1,
     (signed_bound y E he L hb).2⟩

theorem strict_cover {W:Type} (Val:W→Prop) (output:W→Int)
 (S:List W) (ρ Lε:Int) (hsep:Lε<ρ)
 (hpositive:∃ w,Val w ∧ ρ≤output w)
 (hsmall:(∀ w∈S,¬Val w)→∀ w,output w≤Lε) :
 ∃ w∈S,Val w := by
 classical
 by_cases hn : ∃ w∈S,Val w
 · exact hn
 · obtain ⟨w,hw,hlarge⟩:=hpositive
   have ha:∀ x∈S,¬ Val x := by
     intro x hx hv
     exact hn ⟨x,hx,hv⟩
   exact False.elim (Int.not_le_of_gt hsep (Int.le_trans hlarge (hsmall ha w)))

theorem phase_margin (h e B:Int) (hs:B+e<h)
 (x r:Int) (hre:-e≤r ∧ r≤e) (hx:x=h+r) :
 B<x := by omega

-- If the signed low-noise sum is inside distance B of zero and the target
-- inside e of the opposite half of the same circle, it is impossible
-- when B+e<h. This keeps the modulus quotient fully explicit.
theorem circular_half_separation (h e B x a r z k:Int)
 (hh:0<h) (ha:-B≤a ∧ a≤B) (hr:-e≤r ∧ r≤e)
 (hs:B+e<h) (hsmall:x=a+(2*h)*z) (hhalf:x=h+r+(2*h)*k) : False := by
 have hd : (2*h)*(z-k)=h+r-a := by
   rw [Int.mul_sub]
   omega
 by_cases hz : z-k≤0
 · have h0:=Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤2*h by omega) hz
   omega
 · have hz1 : 1≤z-k := by omega
   have h1:=Int.mul_le_mul_of_nonneg_left hz1 (show 0≤2*h by omega)
   rw [Int.mul_one] at h1
   omega

-- Exact residue decoding after the signed-span approximation: an error
-- strictly smaller than a phase-step h cannot change its integer level.
theorem small_multiple_zero (h k d:Int) (hh:0<h)
 (hk:d=h*k) (hd:-h<d ∧ d<h) : k=0 := by
 by_cases hp : 0<k
 · have h1 : 1≤k := by omega
   have h2:=Int.mul_le_mul_of_nonneg_left h1 (show 0≤h by omega)
   rw [Int.mul_one] at h2
   omega
 · by_cases hn : k<0
   · have h1 : k≤ -1 := by omega
     have h2:=Int.mul_le_mul_of_nonneg_left h1 (show 0≤h by omega)
     have h3 : h*(-1) = -h := by simp
     rw [h3] at h2
     omega
   · omega

theorem phase_level_decode (p h v c z d:Int) (hh:0<h)
 (hd:d=h*(v-c-p*z)) (herr:-h<d ∧ d<h) :
 v=c+p*z := by
 have e:=small_multiple_zero h (v-c-p*z) d hh hd herr
 omega

theorem budget (m n:Nat) (h:2^m≤2^n):m≤n :=
 (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

#print axioms extension_injective
#print axioms collision_difference
#print axioms signed_bound
#print axioms signed_rep
#print axioms bounded_rep
#print axioms strict_cover
#print axioms phase_margin
#print axioms circular_half_separation
#print axioms small_multiple_zero
#print axioms phase_level_decode
#print axioms budget
end R2297
