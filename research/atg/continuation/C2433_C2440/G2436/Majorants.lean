import FullArithOps
namespace G2436
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut
open ATG.BinaryPVBoundedInduction ATG.BinaryPVFOL
open ATG.AdviceNative2431 G2428
noncomputable section

/- Syntactic upper envelope. Length and msp are replaced by projections;
notation recursion is replaced by its *actual formed bound*. No uniform
polynomial degree search or unbounded exponentiation occurs. -/
mutual
def coverCode : {n : Nat} → Code n → Code n
 | _, .zero => .zero
 | _, .succ => .succ
 | _, .add => .add
 | _, .mul => .mul
 | _, .len => .compose (.var 0)
 | _, .msp => .compose (.var 0)
 | _, .smash => .smash
 | _, .compose t => .compose (coverTerm t)
 | _, .notation _ _ _ b => coverCode b
def coverTerm : {n : Nat} → Term n → Term n
 | _, .var i => .var i
 | _, .app c ts => .app (coverCode c) (fun j=>coverTerm (ts j))
end

mutual
theorem code_cover : {n : Nat} → (c : Code n) → (x y : Args n) →
 (∀ j,x j≤y j) → evalCode c x≤evalCode (coverCode c) y
 | _, .zero, x,y,h => by simp [evalCode,coverCode]
 | _, .succ,x,y,h => by simpa [evalCode,coverCode] using Nat.succ_le_succ (h 0)
 | _, .add,x,y,h => by simpa [evalCode,coverCode] using Nat.add_le_add (h 0) (h 1)
 | _, .mul,x,y,h => by simpa [evalCode,coverCode] using Nat.mul_le_mul (h 0) (h 1)
 | _, .len,x,y,h => by
   simpa [evalCode,coverCode,evalTerm] using (size_self_le (x 0)).trans (h 0)
 | _, .msp,x,y,h => by
   simpa [evalCode,coverCode,evalTerm,msp] using (Nat.div_le_self (x 0) (2^(x 1))).trans (h 0)
 | _, .smash,x,y,h => by
   simp only [coverCode,evalCode,smash]
   exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.size_le_size (h 0)) (Nat.size_le_size (h 1)))
 | _, .compose t,x,y,h => term_cover t x y h
 | _, .notation g h0 h1 b,x,y,h =>
   (notation_bound g h0 h1 b x).trans (code_cover b x y h)
theorem term_cover : {n : Nat} → (t : Term n) → (x y : Args n) →
 (∀ j,x j≤y j) → evalTerm t x≤evalTerm (coverTerm t) y
 | _, .var i,x,y,h => h i
 | _, .app c ts,x,y,h => code_cover c _ _ (fun j=>term_cover (ts j) x y h)
end

/-- Constant formed numerical term using only succ and zero. -/
def numTerm {n : Nat} : Nat → Term n
 | 0 => z
 | k+1 => succ (numTerm k)

theorem numTerm_exact {n : Nat} (k : Nat) (x : Args n) :
 evalTerm (numTerm k) x=k := by
 induction k with
 | zero => rfl
 | succ k ih => simp [numTerm,succ,evalTerm,evalCode,ih]

def powTerm {n : Nat} (a t : Term n) : Term n :=
 .app paidPower ![t,a]

theorem powTerm_exact {n : Nat} (a t : Term n) (x : Args n) :
 evalTerm (powTerm a t) x=(evalTerm a x)^G2420.bits (evalTerm t x) := by
 unfold powTerm
 change evalCode paidPower (fun j=>evalTerm (![t,a] j) x)=_
 rw [ATG.BinaryPVCompare.eval_vec2]
 rw [←size_bits,←paidPower_exact (evalTerm t x) (evalTerm a x)]
 congr 1
 funext j
 cases j using Fin.cases
 · rfl
 · rename_i l;rw [Fin.eq_zero l];rfl

/-- Every normal witness bound of a structurally translated native
Sigma-formula is an actual formed term; even nested pack powers have
formed paid-power terms. -/
theorem normal_bound_formed {H : G2420.Hull} {B : Bridge H} (o : G2420.ArithOps H)
 {n} {p : BForm n} {a : G2420.Sigma H n} (h : Translated B p a) :
 ∃ t : Term n, ∀ x,evalTerm t x=(a.normal o).bound.run x := by
 induction h with
 | sharp hp =>
   exact ⟨one,fun _=>rfl⟩
 | and h j ih ij =>
   obtain ⟨u,hu⟩:=ih;obtain ⟨v,hv⟩:=ij
   refine ⟨mul u v,fun x=>?_⟩
   change evalTerm u x*evalTerm v x=_
   rw [hu,hv]
   rfl
 | or h j ih ij =>
   obtain ⟨u,hu⟩:=ih;obtain ⟨v,hv⟩:=ij
   refine ⟨add u v,fun x=>?_⟩
   change evalTerm u x+evalTerm v x=_
   rw [hu,hv]
   rfl
 | someLE t M h ih =>
   refine ⟨mul (succ t) M,fun x=>?_⟩
   rfl
 | allLen t M h ih =>
   refine ⟨powTerm M (succ (mul (numTerm 2) t)),fun x=>?_⟩
   rw [powTerm_exact]
   rfl

def upper {n : Nat} (t : Term n) (child : Term (n+1)) : Term n :=
 succ (ATG.BinaryPVProof.substTerm (Fin.cases t Term.var) (coverTerm child))

theorem upper_eval {n : Nat} (t : Term n) (child : Term (n+1))
 (x : Args n) (y : Nat) (hy : y≤evalTerm t x) :
 evalTerm child (push y x)<evalTerm (upper t child) x := by
 have h := term_cover child (push y x) (push (evalTerm t x) x) (by
   intro j;cases j using Fin.cases
   · exact hy
   · exact le_rfl)
 unfold upper
 change evalTerm child (push y x)<evalTerm (ATG.BinaryPVProof.substTerm (Fin.cases t Term.var) (coverTerm child)) x+1
 -- exact standard substitution semantics via archived value substitution
 have hv := ATG.BinaryPVProof.value_subst ATG.BinaryPVFOL.standardStructure (Fin.cases t Term.var)
   (coverTerm child) x
 simp only [ATG.BinaryPVFOL.standard_value] at hv
 rw [hv]
 have he : ATG.BinaryPVProof.envSub standardStructure x (Fin.cases t Term.var)=push (evalTerm t x) x := by
   funext j
   cases j using Fin.cases
   · exact standard_value t x
   · rfl
 rw [he]
 exact Nat.lt_succ_of_le h

theorem upper_pos {n : Nat} (t : Term n) (child : Term (n+1)) (x : Args n) :
 0<evalTerm (upper t child) x := by unfold upper;exact Nat.zero_lt_succ _

/-- The two majorant obligations in the exact native compiler. -/
theorem native_majorants {H : G2420.Hull} {B : Bridge H} (o : G2420.ArithOps H)
 {n : Nat} (t : Term n) {p : BForm (n+1)} {a : G2420.Sigma H (n+1)}
 (h : Translated B p a) :
 ∃ M : Term n,(∀ x y,y≤(B.t t).run x→(a.normal o).bound.run (G2420.push y x)≤(B.t M).run x) ∧
   (∀ x y,y≤G2420.bits ((B.t t).run x)→(a.normal o).bound.run (G2420.push y x)≤(B.t M).run x) ∧
   (∀ x,(B.t M).run x>0) := by
 obtain ⟨W,hW⟩:=normal_bound_formed o h
 refine ⟨upper t W,?_,?_,upper_pos t W⟩
 · intro x y hy
   change _≤evalTerm (upper t W) x
   rw [←hW]
   exact (upper_eval t W x y hy).le
 · intro x y hy
   change _≤evalTerm (upper t W) x
   rw [←hW]
   have hlen : y≤evalTerm t x := hy.trans (by rw [←size_bits];exact size_self_le _)
   exact (upper_eval t W x y hlen).le

#print axioms code_cover
#print axioms term_cover
#print axioms powTerm_exact
#print axioms normal_bound_formed
#print axioms native_majorants
end
end G2436
