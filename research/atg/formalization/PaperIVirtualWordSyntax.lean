import TwoSortedSemantics

/-! Exact virtual string substitution over the literal old bounded
number syntax. Each virtual word is described by a bounded term for its
length and a pure bounded predicate for each bit. The de Bruijn depth
advances under every numeric binder. This permits the F,a,O projections
of the native lower matrix to be eliminated without string quantifiers,
once their physical pair/output descriptions are instantiated. -/
namespace PaperI.VirtualWordSyntax
open ATG.TwoSorted
noncomputable section

structure Words where
  length : Nat→Nat→NTerm
  bit : Nat→Nat→NTerm→Formula
  equal : Nat→Nat→Nat→Formula

def virtTerm (W : Words) (d : Nat) : NTerm→NTerm
  | .zero=>.zero
  | .one=>.one
  | .var i=>.var i
  | .add a b=>.add (virtTerm W d a) (virtTerm W d b)
  | .mul a b=>.mul (virtTerm W d a) (virtTerm W d b)
  | .length i=>W.length d i

def virtFormula (W : Words) (d : Nat) : Formula→Formula
  | .truth=>.truth
  | .falsum=>.falsum
  | .eq a b=>.eq (virtTerm W d a) (virtTerm W d b)
  | .le a b=>.le (virtTerm W d a) (virtTerm W d b)
  | .bit t i=>W.bit d i (virtTerm W d t)
  | .strEq i j=>W.equal d i j
  | .and a b=>.and (virtFormula W d a) (virtFormula W d b)
  | .or a b=>.or (virtFormula W d a) (virtFormula W d b)
  | .implies a b=>.implies (virtFormula W d a) (virtFormula W d b)
  | .not a=>.not (virtFormula W d a)
  | .allLE t a=>.allLE (virtTerm W d t) (virtFormula W (d+1) a)
  | .someLE t a=>.someLE (virtTerm W d t) (virtFormula W (d+1) a)

theorem virtual_term (M : Model) (W : Words) (s v : SEnv M)
    (R : Nat→NEnv M→Prop)
    (hlen : ∀ d n j,R d n→evalTerm M n s (W.length d j)=M.length (v j))
    (t : NTerm) (d : Nat) (n : NEnv M) (hR : R d n) :
    evalTerm M n s (virtTerm W d t)=evalTerm M n v t := by
  induction t with
  | zero|one|var=>rfl
  | add a b ha hb=>simp [virtTerm,evalTerm,ha,hb]
  | mul a b ha hb=>simp [virtTerm,evalTerm,ha,hb]
  | length j=>exact hlen d n j hR

theorem virtual_eval (M : Model) (W : Words) (s v : SEnv M)
    (R : Nat→NEnv M→Prop)
    (hpush : ∀ d n,R d n→∀ x,R (d+1) (push x n))
    (hlen : ∀ d n j,R d n→evalTerm M n s (W.length d j)=M.length (v j))
    (hbit : ∀ d n j t,R d n→(Eval M n s (W.bit d j t)↔M.bit (evalTerm M n s t) (v j)))
    (heq : ∀ d n i j,R d n→(Eval M n s (W.equal d i j)↔v i=v j))
    (p : Formula) (d : Nat) (n : NEnv M) (hR : R d n) :
    Eval M n s (virtFormula W d p)↔Eval M n v p := by
  induction p generalizing d n with
  | truth|falsum=>rfl
  | eq a b|le a b=>simp [virtFormula,Eval,virtual_term M W s v R hlen _ d n hR]
  | bit t i=>
    simpa [virtFormula,Eval,virtual_term M W s v R hlen _ d n hR] using
      hbit d n i (virtTerm W d t) hR
  | strEq i j=>exact heq d n i j hR
  | not p ih=>simp [virtFormula,Eval,ih _ _ hR]
  | and p q ih ih'|or p q ih ih'|implies p q ih ih'=>
    simp [virtFormula,Eval,ih _ _ hR,ih' _ _ hR]
  | allLE t p ih|someLE t p ih=>
    simp [virtFormula,Eval,virtual_term M W s v R hlen t d n hR,
      fun x=>ih (d+1) (push x n) (hpush d n hR x)]

/-- The actual raw verifier and native checked chronology have no
string equality; their virtual projections therefore require only bit
and length descriptions, not any additional equality oracle. -/
def noStringEquality : Formula→Prop
  | .strEq _ _=>False
  | .and a b | .or a b | .implies a b=>noStringEquality a∧noStringEquality b
  | .not a | .allLE _ a | .someLE _ a=>noStringEquality a
  | _=>True

theorem virtual_eval_noeq (M : Model) (W : Words) (s v : SEnv M)
    (R : Nat→NEnv M→Prop)
    (hpush : ∀ d n,R d n→∀ x,R (d+1) (push x n))
    (hlen : ∀ d n j,R d n→evalTerm M n s (W.length d j)=M.length (v j))
    (hbit : ∀ d n j t,R d n→(Eval M n s (W.bit d j t)↔M.bit (evalTerm M n s t) (v j)))
    (p : Formula) (hp : noStringEquality p) (d : Nat) (n : NEnv M) (hR : R d n) :
    Eval M n s (virtFormula W d p)↔Eval M n v p := by
  induction p generalizing d n with
  | truth|falsum=>rfl
  | eq a b|le a b=>simp [virtFormula,Eval,virtual_term M W s v R hlen _ d n hR]
  | bit t i=>
    simpa [virtFormula,Eval,virtual_term M W s v R hlen _ d n hR] using
      hbit d n i (virtTerm W d t) hR
  | strEq i j=>exact False.elim hp
  | not p ih=>simp [virtFormula,Eval,ih hp _ _ hR]
  | and p q ih ih'|or p q ih ih'|implies p q ih ih'=>
    exact by
      have hh : noStringEquality p∧noStringEquality q := hp
      simp [virtFormula,Eval,ih hh.1 _ _ hR,ih' hh.2 _ _ hR]
  | allLE t p ih|someLE t p ih=>
    simp [virtFormula,Eval,virtual_term M W s v R hlen t d n hR,
      fun x=>ih hp (d+1) (push x n) (hpush d n hR x)]

#print axioms virtual_eval_noeq
#print axioms virtual_term
#print axioms virtual_eval
end
end PaperI.VirtualWordSyntax
