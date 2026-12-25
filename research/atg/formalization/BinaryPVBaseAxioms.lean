import BinaryPVOpenInduction

/-! Literal twelve Jeřábek (2006) Def. 2.1 arithmetic matrices in the
intrinsic binary Pv language, universally closed by the genuine
ultrapower cut semantics. The explicit source uses x,y as two free
variables; unused variables in one/zero variable axioms are harmless. -/
namespace ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 900000

def z {n:Nat}:Term n:=.app .zero Fin.elim0
def succ {n:Nat}(t:Term n):Term n:=.app .succ (fun _=>t)
def one {n:Nat}:Term n:=succ z
def two {n:Nat}:Term n:=succ one
def add {n:Nat}(a b:Term n):Term n:=.app .add ![a,b]
def mul {n:Nat}(a b:Term n):Term n:=.app .mul ![a,b]
def len {n:Nat}(a:Term n):Term n:=.app .len (fun _=>a)
def ms {n:Nat}(a b:Term n):Term n:=.app .msp ![a,b]
def sh {n:Nat}(a b:Term n):Term n:=.app .smash ![a,b]
def iffF {n:Nat}(a b:OpenFormula n):OpenFormula n:=.and (.imp a b) (.imp b a)

def x:Term 2:=.var 0
def y:Term 2:=.var 1

def basic12:List (OpenFormula 2):=[
  .eq (add x z) x,
  .eq (add x (succ y)) (succ (add x y)),
  .le z x,
  iffF (.le (succ y) x) (.and (.le y x) (.not (.eq y x))),
  .eq (len z) z,
  .imp (.not (.eq x z)) (.eq (len x) (succ (len (ms x one)))),
  .eq (ms x z) x,
  .or (.eq (ms x y) (mul two (ms x (succ y))))
      (.eq (ms x y) (succ (mul two (ms x (succ y))))),
  .eq (mul x z) z,
  .eq (mul x (succ y)) (add (mul x y) x),
  .eq (sh z one) one,
  .imp (.not (.eq x z))
    (.and (.eq (sh x one) (mul two (sh (ms x one) one)))
          (.eq (sh y x) (mul (sh y one) (sh y (ms x one)))))
]

theorem size_half (n:Nat)(h:n≠0):n.size=(msp n 1).size+1:=by
  have he:Nat.bit n.bodd n.div2=n:=Nat.bit_bodd_div2 n
  have hn:Nat.bit n.bodd n.div2≠0:=by rw [he];exact h
  have hs:=Nat.size_bit hn
  rw [he,Nat.div2_val] at hs
  exact hs

theorem msp_next (a b:Nat):msp a (b+1)=msp a b/2:=by
  unfold msp
  rw [Nat.div_div_eq_div_mul,pow_succ]

theorem msp_parity (a b:Nat):msp a b=2*msp a (b+1)∨msp a b=2*msp a (b+1)+1:=by
  rw [msp_next]
  omega

theorem smash_step (a b:Nat)(ha:a≠0):
    smash a 1=2*smash (msp a 1) 1 ∧ smash b a=smash b 1*smash b (msp a 1):=by
  unfold smash
  simp only [Nat.size_one,Nat.mul_one,size_half a ha,Nat.mul_add,pow_add,pow_one,Nat.mul_comm 2]
  constructor
  · trivial
  · exact Nat.mul_comm _ _

theorem basic_standard (p:OpenFormula 2)(h:p∈basic12)(env:Args 2):standardEval env p:=by
  simp only [basic12,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [standardEval,iffF,z,succ,one,two,add,mul,len,ms,sh,x,y,evalTerm,evalCode,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one]
  · omega
  · omega
  · omega
  · omega
  · exact Nat.size_zero
  · intro h;exact size_half _ h
  · simp [msp]
  · exact msp_parity _ _
  · omega
  · exact Nat.mul_succ _ _
  · simp [smash]
  · exact smash_step _ _

theorem basic_cut (p:OpenFormula 2)(h:p∈basic12)(env:BArgs 2):cutEval env p:=
  universal_open_transfer p (basic_standard p h) env

#print axioms size_half
#print axioms msp_next
#print axioms msp_parity
#print axioms smash_step
#print axioms basic_standard
#print axioms basic_cut
end
end ATG.BinaryPVBaseAxioms
