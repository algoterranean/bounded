import BoundaryPIND3614
namespace G3638
open G3510 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms ATG.BinaryPVCut
open ATG.BinaryPVGrammarIndependence
noncomputable section
set_option maxHeartbeats 4000000

-- Alternative bounded-recursion completion on the SAME standard Nat
-- domain: guarded branches agree, overflow uses the bound rather than 0.
def altRec {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)
    (x:Args n)(y:Nat):Nat:=
  if hy:y=0 then min (g x) (b (push 0 x))
  else
    let u:=y/2
    let z:=altRec g h0 h1 b x u
    min ((if y%2=0 then h0 else h1) (push z (push u x))) (b (push y x))
termination_by y
decreasing_by omega

theorem alt_bound {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)(x:Args n)(y:Nat):
    altRec g h0 h1 b x y≤b (push y x):=by
  rw [altRec];split
  · rename_i h;subst y;exact min_le_right _ _
  · exact min_le_right _ _
theorem alt_zero {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)(x:Args n)
    (h:g x≤b (push 0 x)):altRec g h0 h1 b x 0=g x:=by
  rw [altRec,dif_pos rfl,min_eq_left h]
theorem alt_even {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)(x:Args n)(y:Nat)(hy:y≠0)
    (h:h0 (push (altRec g h0 h1 b x y) (push y x))≤b (push (2*y) x)):
    altRec g h0 h1 b x (2*y)=h0 (push (altRec g h0 h1 b x y) (push y x)):=by
  rw [altRec,dif_neg (by omega)]
  simp only [show (2*y)/2=y by omega,show (2*y)%2=0 by omega,if_true]
  exact min_eq_left h
theorem alt_odd {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)(x:Args n)(y:Nat)
    (h:h1 (push (altRec g h0 h1 b x y) (push y x))≤b (push (2*y+1) x)):
    altRec g h0 h1 b x (2*y+1)=h1 (push (altRec g h0 h1 b x y) (push y x)):=by
  rw [altRec,dif_neg (by omega)]
  simp only [show (2*y+1)/2=y by omega,show (2*y+1)%2≠0 by omega,if_false]
  exact min_eq_left h

mutual
def altCode : {n:Nat}→Code n→Args n→Nat
  | _,.zero,_=>0
  | _,.succ,x=>x 0+1
  | _,.add,x=>x 0+x 1
  | _,.mul,x=>x 0*x 1
  | _,.len,x=>(x 0).size
  | _,.msp,x=>msp (x 0) (x 1)
  | _,.smash,x=>smash (x 0) (x 1)
  | _,.compose t,x=>altTerm t x
  | _,.notation g h0 h1 b,x=>altRec (altCode g) (altCode h0) (altCode h1) (altCode b) (tail x) (x 0)
def altTerm : {n:Nat}→Term n→Args n→Nat
  | _,.var j,x=>x j
  | _,.app f t,x=>altCode f (fun j=>altTerm (t j) x)
end

def altStructure:Structure where
  Carrier:=Nat
  func:=altCode
  le:=Nat.le

theorem alt_value : {n:Nat}→(t:Term n)→(x:Args n)→value altStructure t x=altTerm t x
  | _,.var _,_=>rfl
  | _,.app f ts,x=>by
    change altCode f _=_
    congr 1;funext j;exact alt_value (ts j) x

theorem alt_appY {n:Nat}(f:Code (n+1))(y:Term (n+1))(x:Args (n+1)):
    altTerm (appY f y) x=altCode f (push (altTerm y x) (tail x)):=by
  change altCode f _=_
  congr 1;funext j;cases j using Fin.cases <;> rfl
theorem alt_appStep {n:Nat}(f:Code (n+2))(u v:Term (n+1))(x:Args (n+1)):
    altTerm (appStep f u v) x=altCode f (push (altTerm u x) (push (altTerm v x) (tail x))):=by
  change altCode f _=_
  congr 1;funext j;cases j using Fin.cases
  · rfl
  · rename_i j;cases j using Fin.cases <;> rfl
theorem alt_appBase {n:Nat}(f:Code n)(x:Args (n+1)):
    altTerm (appBase f) x=altCode f (tail x):=rfl
theorem alt_notation_push {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(x:Args n)(y:Nat):
    altCode (.notation g h0 h1 b) (push y x)=altRec (altCode g) (altCode h0) (altCode h1) (altCode b) x y:=by
  rw [altCode,push_tail,push_zero]

theorem alt_basic (p:OpenFormula 2)(hp:p∈basic12)(x:Args 2):Holds altStructure x (embedOpen p):=by
  have hh:=basic_standard p hp x
  simp only [basic12,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simpa only [embedOpen,Holds,altStructure,alt_value,altTerm,altCode,standardEval,evalTerm,evalCode,
    iffF,z,one,two,succ,add,mul,len,ms,sh,ATG.BinaryPVBaseAxioms.x,ATG.BinaryPVBaseAxioms.y] using hh

theorem alt_termAx {n:Nat}(t:Term n)(x:Args n):Holds altStructure x (embedOpen (termAxiom t)):=by
  change value altStructure (.app (.compose t) (vars n)) x=value altStructure t x
  rw [alt_value,alt_value];rfl

theorem alt_notationAx {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))
    (p:OpenFormula (n+1))(hp:p∈notationAxioms g h0 h1 b)(x:Args (n+1)):
    Holds altStructure x (embedOpen p):=by
  simp only [notationAxioms,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  all_goals simp only [embedOpen,Holds,alt_value]
  all_goals simp only [alt_appY,alt_appStep,alt_appBase,alt_notation_push,
    yVar,z,one,two,mul,succ,altTerm,altCode,altStructure,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one]
  · exact alt_bound _ _ _ _ _ _
  · exact alt_zero _ _ _ _ _
  · intro h;exact alt_even _ _ _ _ _ _ h.1 h.2
  · exact alt_odd _ _ _ _ _ _

theorem alt_pind {n:Nat}(p:OpenFormula (n+1))(x:Args n):Holds altStructure x (pind p):=by
  change Holds altStructure x (pindBase p)→
    (∀ y:Nat,Holds altStructure (extend y x) (pindParent p)→
      Holds altStructure (extend y x) (embedOpen p))→
    ∀ y:Nat,Holds altStructure (extend y x) (embedOpen p)
  intro hz hs y
  have h0:Holds altStructure (extend (0:Nat) x) (embedOpen p):=
    (holds_instance altStructure (embedOpen p) z x).mp hz
  induction y using Nat.strong_induction_on with
  | h y ih=>
    by_cases hy:y=0
    · rw [hy];exact h0
    · apply hs y
      apply (holds_subst altStructure _ _ _).mpr
      rw [parent_env]
      exact ih (y/2) (by omega)

theorem alt_axioms {n:Nat}(p:Form n)(hp:Ax p):∀x:Env altStructure n,Holds altStructure x p:=by
  cases hp with
  | base p hp=>exact alt_basic p hp
  | term t=>exact alt_termAx t
  | «notation» g h0 h1 b p hp=>exact alt_notationAx g h0 h1 b p hp
  | «induction» p=>exact alt_pind p

-- The literal formed term has base 2 exceeding bound 1, with otherwise
-- constant zero steps. Neither guarded base equation constrains the result.
def overflowCode3638:Code 1:=.notation (.compose two) (.compose z) (.compose z) (.compose one)
def overflowSentence3638:Form 0:=.eq (.app overflowCode3638 (fun _=>z)) z

theorem overflow_standard3638:Holds standardStructure Fin.elim0 overflowSentence3638:=by
  unfold overflowSentence3638 overflowCode3638
  change evalCode (.notation (.compose two) (.compose z) (.compose z) (.compose one)) (fun _=>0)=0
  rw [evalCode,recValue]
  rfl

theorem overflow_alt_false3638:¬Holds altStructure Fin.elim0 overflowSentence3638:=by
  unfold overflowSentence3638 overflowCode3638
  change altCode (.notation (.compose two) (.compose z) (.compose z) (.compose one)) (fun _=>0)≠0
  rw [altCode,altRec]
  decide

theorem overflow_not_bare3638:¬Derives [] overflowSentence3638:=by
  intro h
  exact overflow_alt_false3638 (sound altStructure alt_axioms h Fin.elim0 (by simp [validContext]))

theorem overflow_not_neg_bare3638:¬Derives [] (.not overflowSentence3638):=by
  intro h
  exact sound standardStructure standard_axioms h Fin.elim0 (by simp [validContext]) overflow_standard3638

theorem overflow_independent3638:¬Derives [] overflowSentence3638∧¬Derives [] (.not overflowSentence3638):=
  ⟨overflow_not_bare3638,overflow_not_neg_bare3638⟩

#print axioms alt_bound
#print axioms alt_zero
#print axioms alt_even
#print axioms alt_odd
#print axioms alt_value
#print axioms alt_basic
#print axioms alt_termAx
#print axioms alt_notationAx
#print axioms alt_pind
#print axioms alt_axioms
#print axioms overflow_standard3638
#print axioms overflow_alt_false3638
#print axioms overflow_not_bare3638
#print axioms overflow_not_neg_bare3638
#print axioms overflow_independent3638
end
end G3638
