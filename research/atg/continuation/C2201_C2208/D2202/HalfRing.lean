import Std
namespace D2202Half

-- Exact ring-circuit syntax: the two Boolean inputs are only available
-- through the same half-scale residue h. No division, comparison or lift.
inductive Expr where
  | constant : Int→Expr
  | x | y
  | add : Expr→Expr→Expr
  | sub : Expr→Expr→Expr
  | mul : Expr→Expr→Expr

def ev (h : Int) : Expr → Bool → Bool → Int
  | .constant c, _, _ => c
  | .x, a, _ => if a then h else 0
  | .y, _, b => if b then h else 0
  | .add f g,a,b => ev h f a b + ev h g a b
  | .sub f g,a,b => ev h f a b - ev h g a b
  | .mul f g,a,b => ev h f a b * ev h g a b

def diff (f : Bool→Bool→Int) : Int :=
  f true true - f true false - f false true + f false false

def First (h : Int) (f : Bool→Bool→Int) : Prop :=
  ∀ a b c d, h ∣ f a b-f c d

def Second (h : Int) (f : Bool→Bool→Int) : Prop :=
  h*h ∣ diff f

theorem first_add (h : Int) (f g : Bool→Bool→Int)
    (hf : First h f) (hg : First h g) : First h (fun a b=>f a b+g a b) := by
  intro a b c d
  have k:=Int.dvd_add (hf a b c d) (hg a b c d)
  exact (show f a b+g a b-(f c d+g c d) = (f a b-f c d)+(g a b-g c d) by omega) ▸ k

theorem first_sub (h : Int) (f g : Bool→Bool→Int)
    (hf : First h f) (hg : First h g) : First h (fun a b=>f a b-g a b) := by
  intro a b c d
  have k:=Int.dvd_sub (hf a b c d) (hg a b c d)
  exact (show f a b-g a b-(f c d-g c d) = (f a b-f c d)-(g a b-g c d) by omega) ▸ k

theorem first_mul (h : Int) (f g : Bool→Bool→Int)
    (hf : First h f) (hg : First h g) : First h (fun a b=>f a b*g a b) := by
  intro a b c d
  have k:=Int.dvd_add
    (Int.dvd_mul_of_dvd_right (b:=f a b) (hg a b c d))
    (Int.dvd_mul_of_dvd_left (c:=g c d) (hf a b c d))
  have he : f a b*(g a b-g c d)+(f a b-f c d)*g c d = f a b*g a b-f c d*g c d := by
    simp only [Int.mul_sub,Int.sub_mul]
    omega
  rw [he] at k
  exact k

theorem second_add (h : Int) (f g : Bool→Bool→Int)
    (hf : Second h f) (hg : Second h g) : Second h (fun a b=>f a b+g a b) := by
  unfold Second at *
  have he : diff (fun a b=>f a b+g a b)=diff f+diff g := by simp only [diff]; omega
  rw [he]; exact Int.dvd_add hf hg

theorem second_sub (h : Int) (f g : Bool→Bool→Int)
    (hf : Second h f) (hg : Second h g) : Second h (fun a b=>f a b-g a b) := by
  unfold Second at *
  have he : diff (fun a b=>f a b-g a b)=diff f-diff g := by simp only [diff]; omega
  rw [he]; exact Int.dvd_sub hf hg

theorem second_mul (h : Int) (f g : Bool→Bool→Int)
    (hf1 : First h f) (hg1 : First h g) (hf2 : Second h f) (hg2 : Second h g) :
    Second h (fun a b=>f a b*g a b) := by
  unfold Second at *
  have he : diff (fun a b=>f a b*g a b)=
      f true true*diff g + diff f*g false false
      + (f true true-f true false)*(g true false-g false false)
      + (f true true-f false true)*(g false true-g false false) := by
    unfold diff
    simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul]
    omega
  rw [he]
  exact Int.dvd_add (Int.dvd_add (Int.dvd_add
    (Int.dvd_mul_of_dvd_right hg2) (Int.dvd_mul_of_dvd_left hf2))
    (Int.mul_dvd_mul (hf1 true true true false) (hg1 true false false false)))
    (Int.mul_dvd_mul (hf1 true true false true) (hg1 false true false false))

theorem ring_jet (h : Int) (e : Expr) :
    First h (ev h e) ∧ Second h (ev h e) := by
  induction e with
  | constant c =>
    constructor
    · intro a b d f; simp [ev]
    · have hz : -c+c=0 := by omega
      simp [Second,diff,ev,hz]
  | x =>
    constructor
    · intro a b c d; cases a <;> cases c <;> simp [ev,Int.dvd_neg]
    · simp [Second,diff,ev]
  | y =>
    constructor
    · intro a b c d; cases b <;> cases d <;> simp [ev,Int.dvd_neg]
    · simp [Second,diff,ev]
  | add f g ihf ihg =>
    exact ⟨first_add h _ _ ihf.1 ihg.1, second_add h _ _ ihf.2 ihg.2⟩
  | sub f g ihf ihg =>
    exact ⟨first_sub h _ _ ihf.1 ihg.1, second_sub h _ _ ihf.2 ihg.2⟩
  | mul f g ihf ihg =>
    exact ⟨first_mul h _ _ ihf.1 ihg.1, second_mul h _ _ ihf.1 ihg.1 ihf.2 ihg.2⟩

-- If modulus m divides h² (as for m=2^s, h=2^(s−1), s≥2),
-- every +,-,* circuit has zero mixed second difference modulo m.
theorem half_ring_mixed_zero (m h : Int) (e : Expr) (hh : m ∣ h*h) :
    m ∣ diff (ev h e) := Int.dvd_trans hh (ring_jet h e).2

-- An exact AND/implication half-lift would have mixed difference h,
-- contradicting m ∤ h. Congruences are stated directly as divisibility.
theorem cannot_half_and (m h : Int) (e : Expr) (hh : m ∣ h*h) (hn : ¬m ∣ h)
    (h00 : m ∣ ev h e false false)
    (h01 : m ∣ ev h e false true)
    (h10 : m ∣ ev h e true false)
    (h11 : m ∣ ev h e true true-h) : False := by
  have hmix := half_ring_mixed_zero m h e hh
  have he := Int.dvd_add (Int.dvd_sub (Int.dvd_sub h11 h10) h01) h00
  have hd : diff (ev h e)-h =
      (ev h e true true-h)-ev h e true false-ev h e false true+ev h e false false := by simp only [diff]; omega
  rw [←hd] at he
  have hz := Int.dvd_sub hmix he
  have hfinal : diff (ev h e)-(diff (ev h e)-h)=h := by omega
  rw [hfinal] at hz
  exact hn hz

-- Stronger: even the small nonzero errors used by the GLN modular
-- approximation cannot repair the missing mixed interaction if inputs are
-- exact half-lifts. The four signed errors can alter the mixed difference
-- by at most 4e, while h=m/2.
theorem cannot_approx_half_and (m h e : Int) (f : Expr)
    (hm : m=2*h) (hp : 0<h) (he : 4*e<h) (hh : m ∣ h*h)
    (h00 : ∃ k δ : Int, ev h f false false=m*k+δ ∧ -e≤δ ∧ δ≤e)
    (h01 : ∃ k δ : Int, ev h f false true=m*k+δ ∧ -e≤δ ∧ δ≤e)
    (h10 : ∃ k δ : Int, ev h f true false=m*k+δ ∧ -e≤δ ∧ δ≤e)
    (h11 : ∃ k δ : Int, ev h f true true=h+m*k+δ ∧ -e≤δ ∧ δ≤e) : False := by
  obtain ⟨k00,d00,e00,l00,u00⟩ := h00
  obtain ⟨k01,d01,e01,l01,u01⟩ := h01
  obtain ⟨k10,d10,e10,l10,u10⟩ := h10
  obtain ⟨k11,d11,e11,l11,u11⟩ := h11
  have hmix := half_ring_mixed_zero m h f hh
  let z:=h+d11-d10-d01+d00
  let k:=k11-k10-k01+k00
  have heq : diff (ev h f)=z+m*k := by
    unfold diff z k
    rw [e00,e01,e10,e11]
    simp only [Int.mul_add,Int.mul_sub]
    omega
  rw [heq] at hmix
  have hz := Int.dvd_sub hmix (Int.dvd_mul_right m k)
  have hz' : m ∣ z := by
    have he' : z+m*k-m*k=z := by omega
    rw [he'] at hz
    exact hz
  have hpos : 0<z := by unfold z; omega
  have hlt : z<m := by unfold z; omega
  exact (by omega : ¬m≤z) (Int.le_of_dvd hpos hz')

theorem dyadic_square_zero (k : Nat) :
    (2:Int)^(k+2) ∣ (2:Int)^(k+1)*(2:Int)^(k+1) := by
  refine ⟨(2:Int)^k,?_⟩
  rw [←Int.pow_add,←Int.pow_add]
  congr 1
  omega

theorem dyadic_half_nonzero (k : Nat) : ¬(2:Int)^(k+2) ∣ (2:Int)^(k+1) := by
  intro h
  have hp : 0<(2:Int)^(k+1) := Int.pow_pos (by decide)
  have hh:=Int.le_of_dvd hp h
  rw [show k+2=(k+1)+1 by omega,Int.pow_succ] at hh
  omega

#print axioms dyadic_square_zero
#print axioms dyadic_half_nonzero
#print axioms cannot_approx_half_and
#print axioms first_mul
#print axioms second_mul
#print axioms ring_jet
#print axioms half_ring_mixed_zero
#print axioms cannot_half_and
end D2202Half
