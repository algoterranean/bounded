import Std
namespace ROOT2199
open Lean.Grind
variable {R : Type} [CommRing R]
def evalPoly (x : R) : List R → R
 | [] => 0
 | c::cs => c+x*evalPoly x cs
def diffQuot (a : R) : List R → List R
 | [] => []
 | [_] => []
 | _::b::bs => evalPoly a (b::bs) :: diffQuot a (b::bs)
theorem quotient_length (a : R) (p : List R) : (diffQuot a p).length = p.length-1 := by
 induction p with
 | nil => rfl
 | cons c cs ih =>
   cases cs with
   | nil => rfl
   | cons b bs => simp [diffQuot,ih]
theorem factor_difference (a x : R) (p : List R) :
    evalPoly x p - evalPoly a p = (x-a)*evalPoly x (diffQuot a p) := by
 induction p with
 | nil => simp [evalPoly,diffQuot]; grind
 | cons c cs ih =>
   cases cs with
   | nil => simp [evalPoly,diffQuot]; grind
   | cons b bs =>
     change (c+x*evalPoly x (b::bs)) - (c+a*evalPoly a (b::bs)) =
       (x-a)*(evalPoly a (b::bs)+x*evalPoly x (diffQuot a (b::bs)))
     grind
def AllZero (p : List R) : Prop := ∀ c ∈ p, c=0
theorem eval_zero (p : List R) (x : R) (h : AllZero p) : evalPoly x p = 0 := by
 induction p with
 | nil => rfl
 | cons c cs ih =>
   have hc := h c (by simp)
   have hs : AllZero cs := fun b hb=>h b (by simp [hb])
   simp [evalPoly,hc,ih hs]
   grind
theorem recover_zero_from_difference (a : R) (p : List R) (h : evalPoly a p=0)
    (hq : AllZero (diffQuot a p)) : AllZero p := by
 induction p with
 | nil => simp [AllZero]
 | cons c cs ih =>
   cases cs with
   | nil =>
     intro x hx
     have e : x=c := by simpa using hx
     subst x
     simp [evalPoly] at h
     grind
   | cons b bs =>
     change AllZero (evalPoly a (b::bs)::diffQuot a (b::bs)) at hq
     have ht := hq (evalPoly a (b::bs)) (by simp)
     have hqt : AllZero (diffQuot a (b::bs)) := fun z hz=> hq z (by simp [hz])
     have hs := ih ht hqt
     have hc : c=0 := by change c+a*evalPoly a (b::bs)=0 at h;rw [ht] at h;grind
     intro z hz
     rcases List.mem_cons.mp hz with e|e
     · exact e.trans hc
     · exact hs z e
def UnitDiff (xs : List R) : Prop :=
  match xs with
  | [] => True
  | a::as => (∀ x ∈ as, ∃ u : R, u*(x-a)=1) ∧ UnitDiff as
theorem unit_cancel (x u v : R) (h : u*x=1) (hz : x*v=0) : v=0 := by
  grind
-- Interpolation uniqueness with no integral-domain axiom: works even modulo
-- prime powers. All differences are units, not merely nonzero.
theorem interpolation_injective_zero (xs : List R) (p : List R)
    (hlen : p.length ≤ xs.length) (hd : UnitDiff xs)
    (hzero : ∀ x ∈ xs, evalPoly x p=0) : AllZero p := by
 induction xs generalizing p with
 | nil =>
   have hp : p=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
   subst p; simp [AllZero]
 | cons a as ih =>
   have ha := hzero a (by simp)
   have hqLen : (diffQuot a p).length ≤ as.length := by rw [quotient_length]; simp at hlen; omega
   change (∀ x ∈ as, ∃ u : R, u*(x-a)=1) ∧ UnitDiff as at hd
   have hqzero : ∀ x ∈ as, evalPoly x (diffQuot a p)=0 := by
     intro x hx
     obtain ⟨u,hu⟩ := hd.1 x hx
     have h1 := factor_difference a x p
     rw [ha,hzero x (by simp [hx])] at h1
     have hz : (x-a)*evalPoly x (diffQuot a p)=0 := by grind
     exact unit_cancel _ u _ hu hz
   exact recover_zero_from_difference a p ha (ih (diffQuot a p) hqLen hd.2 hqzero)

-- Explicit interpolation existence by Newton correction.  No division
-- except multiplying by actual witnesses of invertible differences.
def padd : List R → List R → List R
 | [], q => q
 | p, [] => p
 | c::cs,d::ds => (c+d)::padd cs ds

theorem padd_length (p q : List R) : (padd p q).length ≤ max p.length q.length := by
 induction p generalizing q with
 | nil => simp [padd]
 | cons c cs ih =>
   cases q with
   | nil => simp [padd]
   | cons d ds =>
     change (padd cs ds).length+1 ≤ max (cs.length+1) (ds.length+1)
     have e:=ih ds
     omega

theorem eval_add (x : R) (p q : List R) :
    evalPoly x (padd p q) = evalPoly x p + evalPoly x q := by
 induction p generalizing q with
 | nil => simp [padd,evalPoly]; grind
 | cons c cs ih =>
   cases q with
   | nil => simp [padd,evalPoly]; grind
   | cons d ds =>
     change c+d + x*evalPoly x (padd cs ds) =
       (c+x*evalPoly x cs)+(d+x*evalPoly x ds)
     rw [ih]; grind

theorem eval_scale (x v : R) (p : List R) :
    evalPoly x (p.map (fun a=>v*a)) = v*evalPoly x p := by
 induction p with
 | nil => simp [evalPoly]; grind
 | cons c cs ih =>
   change v*c+x*evalPoly x (cs.map (fun a=>v*a))=v*(c+x*evalPoly x cs)
   rw [ih]; grind

def mulLin (a : R) (p : List R) : List R := padd (0::p) (p.map (fun c => -a*c))
theorem mulLin_len (a : R) (p : List R) : (mulLin a p).length ≤ p.length+1 := by
 unfold mulLin
 have h:=padd_length (0::p) (p.map (fun c=> -a*c))
 simp at h
 exact h

theorem eval_mulLin (a x : R) (p : List R) :
    evalPoly x (mulLin a p) = (x-a)*evalPoly x p := by
 unfold mulLin
 rw [eval_add,eval_scale]
 change 0+x*evalPoly x p + -a*evalPoly x p = (x-a)*evalPoly x p
 grind

theorem interpolate_exists (xs : List R) (f : R → R) (hd : UnitDiff xs) :
    ∃ p : List R, p.length ≤ xs.length ∧ ∀ x ∈ xs, evalPoly x p=f x := by
 classical
 induction xs generalizing f with
 | nil => exact ⟨[],by simp,by simp⟩
 | cons a as ih =>
   change (∀ x ∈ as, ∃ u : R, u*(x-a)=1) ∧ UnitDiff as at hd
   let u : R → R := fun x => if h : x∈as then Classical.choose (hd.1 x h) else 0
   have hu (x : R) (hx : x∈as) : u x * (x-a)=1 := by
     unfold u
     rw [dif_pos hx]
     exact Classical.choose_spec (hd.1 x hx)
   obtain ⟨q,hql,hq⟩ := ih (fun x=>u x*(f x-f a)) hd.2
   let p := padd [f a] (mulLin a q)
   refine ⟨p,?_,?_⟩
   · have h:=padd_length [f a] (mulLin a q)
     have h2:=mulLin_len a q
     simp [p] at *
     omega
   · intro x hx
     change evalPoly x (padd [f a] (mulLin a q)) = f x
     rw [eval_add,eval_mulLin]
     change f a+x*0+(x-a)*evalPoly x q=f x
     rcases List.mem_cons.mp hx with rfl|hx
     · grind
     · rw [hq x hx]
       have e:=hu x hx
       grind

theorem eval_neg (x : R) (q : List R) :
    evalPoly x (q.map (fun a=> -a)) = -evalPoly x q := by
 induction q with
 | nil => simp [evalPoly]; grind
 | cons c cs ih =>
   change -c+x*evalPoly x (cs.map (fun a=> -a))= -(c+x*evalPoly x cs)
   rw [ih];grind
theorem eq_of_addneg_zero (p q : List R) (hs : p.length=q.length)
    (h : AllZero (padd p (q.map (fun a=> -a)))) : p=q := by
 induction p generalizing q with
 | nil => exact (List.length_eq_zero_iff.mp hs.symm).symm
 | cons c cs ih =>
   cases q with
   | nil => simp at hs
   | cons d ds =>
     change AllZero ((c + -d)::padd cs (ds.map (fun a=> -a))) at h
     have hcd := h (c + -d) (by simp)
     have e : c=d := by grind
     have ht : AllZero (padd cs (ds.map (fun a=> -a))) := fun z hz=>h z (by simp [hz])
     have he:=ih ds (by simpa using hs) ht
     simp [e,he]
theorem interpolation_unique (xs : List R) (p q : List R) (hd : UnitDiff xs)
    (hp : p.length ≤ xs.length) (he : p.length=q.length)
    (hv : ∀ x ∈ xs, evalPoly x p=evalPoly x q) : p=q := by
    let diff := padd p (q.map (fun a=> -a))
    have hl : diff.length ≤ xs.length := by
      have k:=padd_length p (q.map (fun a=> -a))
      simp [←he] at k
      exact Nat.le_trans k hp
    have hz : ∀ x ∈ xs, evalPoly x diff=0 := by
      intro x hx
      change evalPoly x (padd p (q.map (fun a=> -a)))=0
      rw [eval_add,eval_neg,hv x hx]; grind
    exact eq_of_addneg_zero p q he (interpolation_injective_zero xs diff hl hd hz)

-- Lifting a residue inverse through the nilpotent ideal (1-u*a).
def geomSum (r : R) : Nat → R
 | 0 => 0
 | n+1 => 1 + r*geomSum r n
theorem geom_identity (r : R) (n : Nat) : (1-r)*geomSum r n=1-r^n := by
 induction n with
 | zero => simp [geomSum]; grind
 | succ n ih =>
   rw [geomSum,Lean.Grind.Semiring.pow_succ]
   grind
theorem unit_lift (a u : R) (s : Nat) (h : (1-u*a)^s=0) :
    (u*geomSum (1-u*a) s)*a=1 := by
 have e:=geom_identity (1-u*a) s
 rw [h] at e
 grind
#print axioms quotient_length
#print axioms factor_difference
#print axioms eval_zero
#print axioms recover_zero_from_difference
#print axioms unit_cancel
#print axioms interpolation_injective_zero
#print axioms padd_length
#print axioms eval_add
#print axioms eval_scale
#print axioms mulLin_len
#print axioms eval_mulLin
#print axioms interpolate_exists
#print axioms eval_neg
#print axioms eq_of_addneg_zero
#print axioms interpolation_unique
#print axioms geom_identity
#print axioms unit_lift
end ROOT2199
