import BinaryPVGrammarBits
import BinaryPVIteration
import BinaryPVCompare
import DependentPack
namespace D2554.Formed
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVGrammarBits ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVSelect
noncomputable section
set_option maxHeartbeats 2000000
-- Same literal low-bit formed recursion as historic NativeVerifier2430.
def lowStep : Code 3 :=
  .compose (add (.var 0)
    (mul (.app bitCode ![.var 2, len (.var 1)]) (sh (.var 1) one)))
def lowCode : Code 2 :=
  .notation (.compose z) lowStep lowStep (.compose (sh (.var 0) one))

theorem mod_double (a k : Nat) :
    a % 2^(k+1) = a % 2^k + a / 2^k % 2 * 2^k := by
  rw [pow_succ]
  have h := Nat.mod_add_div (a % (2^k*2)) (2^k)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
  rw [Nat.mul_comm (2^k)] at h
  exact h.symm

theorem lowStep_exact (r u a : Nat) :
  evalCode lowStep (push r (push u (fun _=>a))) =
  r + a / 2^u.size % 2 * 2^u.size := by
  change r + evalCode bitCode ![a,u.size] * 2^(u.size * Nat.size 1) = _
  rw [bitCode_exact, Nat.size_one, Nat.mul_one]
  rfl

theorem lowCode_exact (c a : Nat) :
  evalCode lowCode (push c (fun _=>a)) = a % 2^c.size := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 (fun _=>a))) 0 = _
      rw [push_tail, recValue_zero]
      · simp [evalCode,evalTerm,z,Nat.size_zero,Nat.mod_one]
      · exact Nat.zero_le _
    · have hsize:c.size=(c/2).size+1 := by simpa [msp] using size_half c hc
      have hh:=ih (c/2) (by omega)
      change recValue _ _ _ _ (tail (push c (fun _=>a))) c=_
      rw [push_tail,recValue,dif_neg hc]
      have he:recValue (evalCode (.compose z)) (evalCode lowStep) (evalCode lowStep)
        (evalCode (.compose (sh (.var 0) one))) (fun _=>a) (c/2)=a % 2^(c/2).size := by
        simpa only [lowCode,evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      rw [lowStep_exact, ←mod_double, ←hsize]
      apply capValue_eq
      change a % 2^c.size ≤ 2^(c.size*Nat.size 1)
      rw [Nat.size_one,Nat.mul_one]
      exact (Nat.mod_lt _ (Nat.pow_pos (by decide))).le

def lowT {n:Nat}(c w:Term n):Term n:=.app lowCode ![c,w]

theorem lowT_exact {n:Nat}(c w:Term n)(x:Args n):
    evalTerm (lowT c w) x=evalTerm w x % 2^(evalTerm c x).size := by
  unfold lowT
  rw [evalTerm,eval_vec2]
  have he:(![evalTerm c x,evalTerm w x]:Args 2)=push (evalTerm c x) (fun _=>evalTerm w x) := by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl
  rw [he,lowCode_exact]

theorem size_bits (a:Nat):a.size=G2420.bits a := by
  induction a using Nat.strong_induction_on with
  | h a ih=>
    by_cases e:a=0
    · simp [e,G2420.bits]
    · have hp:a>0 := by omega
      have hq:a/2<a := by omega
      have hh := ATG.BinaryPVBaseAxioms.size_half a e
      change a.size=(a/2^1).size+1 at hh
      simp only [pow_one] at hh
      rw [ih _ hq,G2420.bits_half a hp] at hh
      have hb:G2420.bits a>0:=by simp [G2420.bits,e]
      omega

/-- The actual width is the bit length of c; the step number is the
    bit length of x, not its numeric magnitude. Smash is the exact
    formed power-of-two pack shift under this paid bound. -/
def quota {n:Nat}(c x:Term n):Term n := sh c x
def appendCell {n:Nat}(c x p w:Term n):Term n :=
  add p (mul w (quota c x))
def priorCell {n:Nat}(c x p:Term n):Term n :=
  lowT (ms (quota c x) one) p
def digitCell {n:Nat}(c x p:Term n):Term n :=
  lowT c (ms p (mul (len c) (len x)))

theorem quota_exact {n:Nat}(c x:Term n)(env:Args n) :
    evalTerm (quota c x) env =
      (2^(evalTerm c env).size)^(G2420.bits (evalTerm x env)) := by
  change 2^((evalTerm c env).size*(evalTerm x env).size)=_
  rw [←Nat.pow_mul,size_bits (evalTerm x env)]

theorem appendCell_exact {n:Nat}(c x p w:Term n)(env:Args n) :
    evalTerm (appendCell c x p w) env=
    G2420.append (2^(evalTerm c env).size) (evalTerm p env)
      (G2420.bits (evalTerm x env)) (evalTerm w env) := by
  change evalTerm p env + evalTerm w env * evalTerm (quota c x) env=_
  rw [quota_exact]
  rfl

theorem priorCell_exact {n:Nat}(c x p:Term n)(env:Args n) :
    evalTerm (priorCell c x p) env=
      D2554.prior (2^(evalTerm c env).size) (evalTerm p env)
        (G2420.bits (evalTerm x env)) := by
  rw [priorCell,lowT_exact]
  change evalTerm p env % 2^((2^((evalTerm c env).size*(evalTerm x env).size))/2).size=_
  rw [size_half_pow];unfold D2554.prior;rw [←Nat.pow_mul,size_bits (evalTerm x env)]

theorem digitCell_exact {n:Nat}(c x p:Term n)(env:Args n) :
    evalTerm (digitCell c x p) env=
      G2420.digit (2^(evalTerm c env).size) (evalTerm p env)
        (G2420.bits (evalTerm x env)) := by
  rw [digitCell,lowT_exact]
  change (evalTerm p env / 2^((evalTerm c env).size*(evalTerm x env).size))%2^(evalTerm c env).size=_
  unfold G2420.digit
  rw [←Nat.pow_mul,size_bits (evalTerm x env)]

/-- With paid bit-length counter and fixed radix width, exact formed
    extension satisfies the dependent stream verifier. -/
theorem formed_chain_append {n:Nat}(c x p w:Term n)(env:Args n)
    (R:Nat→Nat→Nat→Prop)
    (old:D2554.ChainCheck (2^(evalTerm c env).size)
        (G2420.bits (evalTerm x env)) (evalTerm p env) R)
    (hw:evalTerm w env<2^(evalTerm c env).size)
    (good:R (G2420.bits (evalTerm x env)) (evalTerm p env) (evalTerm w env)) :
    D2554.ChainCheck (2^(evalTerm c env).size)
      (G2420.bits (evalTerm x env)+1) (evalTerm (appendCell c x p w) env) R := by
  rw [appendCell_exact]
  exact D2554.chain_extend _ _ _ _ _ (by positivity) hw old good

/-- Produce a clock of exactly min(|c|,i) bits, with a genuine
    length-bounded notation recursion, not an unbounded 2^i. -/
def clippedClockStep : Code 3 := .compose
  (chooseT (leT (succ (len (.var 1))) (.var 2))
    (succ (add (.var 0) (.var 0))) (.var 0))
def clippedClock : Code 2 := .notation (.compose z) clippedClockStep clippedClockStep
  (.compose (sh (.var 0) one))

theorem clippedStep_exact (prev u i:Nat) :
    evalCode clippedClockStep (push prev (push u (fun _=>i)))=
      (if u.size + 1 ≤ i then 2*prev+1 else prev) := by
  change evalCode chooseCode (fun j=>evalTerm
    (![leT (succ (len (.var 1))) (.var 2),succ (add (.var 0) (.var 0)),.var 0] j)
    (push prev (push u (fun _=>i))))=_
  rw [eval_vec3,choose_exact]
  change (if evalCode leCode (fun j=>evalTerm
    (![succ (len (.var 1)),.var 2] j) (push prev (push u (fun _=>i))))=0
    then prev else prev+prev+1)=_
  rw [eval_vec2,le_exact]
  change (if (if u.size + 1 ≤ i then 1 else 0)=0 then prev else prev+prev+1)=_
  by_cases h : u.size + 1 ≤ i <;>simp [h] <;> omega

theorem size_double_odd (p:Nat):(2*p+1).size=p.size+1 := by
  have h:=size_half (2*p+1) (by omega)
  change (2*p+1).size=((2*p+1)/2).size+1 at h
  rw [show (2*p+1)/2=p by omega] at h
  exact h

theorem clippedClock_exact (c i:Nat):
 (evalCode clippedClock (push c (fun _=>i))).size = min c.size i := by
 induction c using Nat.strong_induction_on with
 | h c ih =>
  by_cases hc:c=0
  · subst c
    change (recValue _ _ _ _ (tail (push 0 (fun _=>i))) 0).size=_
    rw [push_tail,recValue_zero]
    · simp [evalCode,evalTerm,z]
    · exact Nat.zero_le _
  · have hsize:c.size=(c/2).size+1:=by simpa [msp] using size_half c hc
    let p:=recValue (evalCode (.compose z)) (evalCode clippedClockStep)
      (evalCode clippedClockStep) (evalCode (.compose (sh (.var 0) one))) (fun _=>i) (c/2)
    have hh : p.size=min (c/2).size i := by
      exact ih _ (by omega)
    change (recValue _ _ _ _ (tail (push c (fun _=>i))) c).size=_
    rw [push_tail,recValue,dif_neg hc]
    simp only [ite_self]
    change (capValue (evalCode clippedClockStep (push p (push (c/2) (fun _=>i))))
      (2^(c.size*Nat.size 1))).size=_
    rw [clippedStep_exact]
    have ho:(if (c/2).size + 1 ≤ i then 2*p+1 else p).size=min c.size i:=by
      by_cases e : (c/2).size + 1 ≤ i
      · rw [if_pos e,size_double_odd,hh,hsize,Nat.min_eq_left (by omega),Nat.min_eq_left e]
      · rw [if_neg e,hh,hsize,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]
    rw [Nat.size_one,Nat.mul_one,capValue_eq]
    · exact ho
    · exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

def indexClockT {n:Nat}(c i:Term n):Term n:=.app clippedClock ![c,i]
theorem indexClock_exact {n:Nat}(c i:Term n)(env:Args n):
    (evalTerm (indexClockT c i) env).size=min (evalTerm c env).size (evalTerm i env) := by
  unfold indexClockT
  rw [evalTerm,eval_vec2]
  have he:(![evalTerm c env,evalTerm i env]:Args 2)=push (evalTerm c env) (fun _=>evalTerm i env):=by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl
  rw [he]
  exact clippedClock_exact _ _

def priorIndex {n:Nat}(w c i p:Term n):Term n:=priorCell w (indexClockT c i) p
def digitIndex {n:Nat}(w c i p:Term n):Term n:=digitCell w (indexClockT c i) p

theorem priorIndex_exact {n:Nat}(w c i p:Term n)(env:Args n)
  (h:evalTerm i env≤(evalTerm c env).size):
  evalTerm (priorIndex w c i p) env=D2554.prior (2^(evalTerm w env).size) (evalTerm p env) (evalTerm i env) := by
  rw [priorIndex,priorCell_exact,←size_bits,indexClock_exact,Nat.min_eq_right h]

theorem digitIndex_exact {n:Nat}(w c i p:Term n)(env:Args n)
  (h:evalTerm i env≤(evalTerm c env).size):
  evalTerm (digitIndex w c i p) env=G2420.digit (2^(evalTerm w env).size) (evalTerm p env) (evalTerm i env) := by
  rw [digitIndex,digitCell_exact,←size_bits,indexClock_exact,Nat.min_eq_right h]

#print axioms clippedClock_exact
#print axioms priorIndex_exact
#print axioms digitIndex_exact
#print axioms quota_exact
#print axioms appendCell_exact
#print axioms priorCell_exact
#print axioms digitCell_exact
#print axioms formed_chain_append
end
end D2554.Formed
