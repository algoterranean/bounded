import FullMagnitude3486

namespace G3486
open G3446 ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVGrammarBits ATG.BinaryPVLiteralGrammar
set_option maxHeartbeats 3000000
noncomputable section

-- This compiler uses the actual ordinary magnitude of every old
-- numeric binding, no implicit length application on .var or guard.
def magTerm {n:Nat}(a b:Map n):NTerm→Term n
  | .var j=>a j
  | .zero=>z
  | .one=>one
  | .length j=>len (b j)
  | .add t u=>add (magTerm a b t) (magTerm a b u)
  | .mul t u=>mul (magTerm a b t) (magTerm a b u)

def magBound {n:Nat}(a b:Map n):Formula→Form n
  | .falsum=>.falsum
  | .truth=>truth
  | .eq t u=>.eq (magTerm a b t) (magTerm a b u)
  | .strEq i j=>.eq (b i) (b j)
  | .le t u=>.le (magTerm a b t) (magTerm a b u)
  | .bit t j=>.eq (bitTerm (b j) (magTerm a b t)) one
  | .not p=>.not (magBound a b p)
  | .and p q=>.and (magBound a b p) (magBound a b q)
  | .or p q=>.or (magBound a b p) (magBound a b q)
  | .implies p q=>.imp (magBound a b p) (magBound a b q)
  | .allLE t p=>.all (.imp (.le (.var 0) (weaken (magTerm a b t)))
      (magBound (bindMap a) (liftMap b) p))
  | .someLE t p=>.some (.and (.le (.var 0) (weaken (magTerm a b t)))
      (magBound (bindMap a) (liftMap b) p))

def magCompile {n:Nat}(a b:Map n):FullFormula→Form n
  | .bounded p=>magBound a b p
  | .falsum=>.falsum
  | .truth=>truth
  | .not p=>.not (magCompile a b p)
  | .and p q=>.and (magCompile a b p) (magCompile a b q)
  | .or p q=>.or (magCompile a b p) (magCompile a b q)
  | .implies p q=>.imp (magCompile a b p) (magCompile a b q)
  | .allN p=>.all (magCompile (bindMap a) (liftMap b) p)
  | .someN p=>.some (magCompile (bindMap a) (liftMap b) p)
  | .allS p=>.all (magCompile (liftMap a) (bindMap b) p)
  | .someS p=>.some (magCompile (liftMap a) (bindMap b) p)

def magEnv (P:Structure){n:Nat}(x:Env P n)(a:Map n):Nat→P.Carrier:=fun j=>value P (a j) x

theorem mag_lift (P:Structure){n:Nat}(x:Env P n)(a:Map n)(y:P.Carrier):
    magEnv P (extend y x) (liftMap a)=magEnv P x a:=by
  funext j;exact value_weaken P (a j) x y

theorem mag_bind (P:Structure){n:Nat}(x:Env P n)(a:Map n)(y:P.Carrier):
    magEnv P (extend y x) (bindMap a)=ATG.TwoSorted.push y (magEnv P x a):=by
  funext j
  cases j with
  | zero=>rfl
  | succ j=>exact congrFun (mag_lift P x a y) j

theorem magTerm_exact (P:Structure){n:Nat}(x:Env P n)(a b:Map n)(t:NTerm):
    value P (magTerm a b t) x=evalTerm (fullMagnitude P) (magEnv P x a) (magEnv P x b) t:=by
  induction t with
  | var j=>rfl
  | zero=>
    change P.func .zero (fun j=>value P (Fin.elim0 j) x)=smallZero P
    have he:(fun j=>value P (Fin.elim0 j) x)= (Fin.elim0 : Fin 0→P.Carrier):=by
      funext j;exact Fin.elim0 j
    rw [he];rfl
  | one=>
    change P.func .succ (fun _=>P.func .zero (fun j=>value P (Fin.elim0 j) x))=smallOne P
    have he:(fun j=>value P (Fin.elim0 j) x)= (Fin.elim0 : Fin 0→P.Carrier):=by
      funext j;exact Fin.elim0 j
    rw [he];rfl
  | length j=>rfl
  | add t u ht hu=>
    change P.func .add (fun j=>value P (![magTerm a b t,magTerm a b u] j) x)=_
    have he:(fun j=>value P (![magTerm a b t,magTerm a b u] j) x)=
      ![value P (magTerm a b t) x,value P (magTerm a b u) x]:=by
        funext j;cases j using Fin.cases <;> first | rfl | (rename_i k; rw [Fin.eq_zero k]; rfl)
    rw [he,ht,hu];rfl
  | mul t u ht hu=>
    change P.func .mul (fun j=>value P (![magTerm a b t,magTerm a b u] j) x)=_
    have he:(fun j=>value P (![magTerm a b t,magTerm a b u] j) x)=
      ![value P (magTerm a b t) x,value P (magTerm a b u) x]:=by
        funext j;cases j using Fin.cases <;> first | rfl | (rename_i k; rw [Fin.eq_zero k]; rfl)
    rw [he,ht,hu];rfl

theorem magBound_exact (P:Structure)(p:Formula):
    ∀ {n:Nat}(x:Env P n)(a b:Map n),
      ATG.BinaryPVFOL.Holds P x (magBound a b p)↔Eval (fullMagnitude P) (magEnv P x a) (magEnv P x b) p:=by
  induction p with
  | falsum=>intros;rfl
  | truth=>intros;simp [magBound,ATG.BinaryPVFOL.truth,ATG.BinaryPVFOL.Holds,Eval]
  | eq t u=>intros;simp only [magBound,ATG.BinaryPVFOL.Holds,Eval,magTerm_exact]
  | strEq i j=>intros;rfl
  | le t u=>intros;simp only [magBound,ATG.BinaryPVFOL.Holds,Eval,magTerm_exact];rfl
  | bit t j=>
    intro n x a b
    change P.func bitCode (fun k=>value P (![b j,magTerm a b t] k) x)=value P one x ↔ _
    have he:(fun k=>value P (![b j,magTerm a b t] k) x)=
      ![value P (b j) x,value P (magTerm a b t) x]:=by
      funext k;cases k using Fin.cases <;> first | rfl | (rename_i l; rw [Fin.eq_zero l]; rfl)
    rw [he,magTerm_exact P,show value P one x=smallOne P from magTerm_exact P x a b .one]
    rfl
  | not p hp=>intros;simp only [magBound,ATG.BinaryPVFOL.Holds,Eval,hp]
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intros;simp only [magBound,ATG.BinaryPVFOL.Holds,Eval,hp,hq]
  | allLE t p hp=>
    intro n x a b
    simp only [magBound,ATG.BinaryPVFOL.Holds,Eval,hp,mag_bind,mag_lift,value_weaken,magTerm_exact]
    rfl
  | someLE t p hp=>
    intro n x a b
    simp only [magBound,ATG.BinaryPVFOL.Holds,Eval,hp,mag_bind,mag_lift,value_weaken,magTerm_exact]
    rfl

theorem magCompile_exact (P:Structure)(p:FullFormula):
    ∀ {n:Nat}(x:Env P n)(a b:Map n),
      ATG.BinaryPVFOL.Holds P x (magCompile a b p)↔FullFormula.Holds (fullMagnitude P) (magEnv P x a) (magEnv P x b) p:=by
  induction p with
  | bounded p=>exact fun x a b=>magBound_exact P p x a b
  | falsum=>intros;rfl
  | truth=>intros;simp [magCompile,ATG.BinaryPVFOL.truth,ATG.BinaryPVFOL.Holds,FullFormula.Holds]
  | not p hp=>intros;simp only [magCompile,ATG.BinaryPVFOL.Holds,FullFormula.Holds,hp]
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intros;simp only [magCompile,ATG.BinaryPVFOL.Holds,FullFormula.Holds,hp,hq]
  | allN p hp | someN p hp | allS p hp | someS p hp=>
    intros;simp only [magCompile,ATG.BinaryPVFOL.Holds,FullFormula.Holds,hp,mag_lift,mag_bind];rfl

def magClosed (p:FullFormula):Form 0:=magCompile (fun _=>z) (fun _=>z) p

#print axioms mag_lift
#print axioms mag_bind
#print axioms magTerm_exact
#print axioms magBound_exact
#print axioms magCompile_exact
end
end G3486
