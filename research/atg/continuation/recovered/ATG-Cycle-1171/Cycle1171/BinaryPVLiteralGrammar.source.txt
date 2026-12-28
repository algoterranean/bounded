import BinaryPVFOL

/-! Literal translation of the old two-sorted language into finite-context,
one-sorted PV formulas. Former number variables are encoded by length;
all former string variables range over ordinary binary words. -/
namespace ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVGrammarBits
open ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 1500000

abbrev Map (n:Nat):=Nat→Term n
def liftMap {n:Nat}(r:Map n):Map (n+1):=weaken∘r
def bindMap {n:Nat}(r:Map n):Map (n+1):=ATG.TwoSorted.push (.var 0) (liftMap r)

def compileTerm {n:Nat}(a b:Map n):NTerm→Term n
  | .var j=>len (a j)
  | .zero=>z
  | .one=>one
  | .length j=>len (b j)
  | .add t u=>add (compileTerm a b t) (compileTerm a b u)
  | .mul t u=>mul (compileTerm a b t) (compileTerm a b u)

def bitTerm {n:Nat}(s i:Term n):Term n:=.app bitCode ![s,i]

def compileBound {n:Nat}(a b:Map n):Formula→Form n
  | .falsum=>.falsum
  | .truth=>truth
  | .eq t u=>.eq (compileTerm a b t) (compileTerm a b u)
  | .strEq i j=>.eq (b i) (b j)
  | .le t u=>.le (compileTerm a b t) (compileTerm a b u)
  | .bit t j=>.eq (bitTerm (b j) (compileTerm a b t)) one
  | .not p=>.not (compileBound a b p)
  | .and p q=>.and (compileBound a b p) (compileBound a b q)
  | .or p q=>.or (compileBound a b p) (compileBound a b q)
  | .implies p q=>.imp (compileBound a b p) (compileBound a b q)
  | .allLE t p=>.all (.imp (.le (len (.var 0)) (weaken (compileTerm a b t)))
      (compileBound (bindMap a) (liftMap b) p))
  | .someLE t p=>.some (.and (.le (len (.var 0)) (weaken (compileTerm a b t)))
      (compileBound (bindMap a) (liftMap b) p))

def compile {n:Nat}(a b:Map n):FullFormula→Form n
  | .bounded p=>compileBound a b p
  | .falsum=>.falsum
  | .truth=>truth
  | .not p=>.not (compile a b p)
  | .and p q=>.and (compile a b p) (compile a b q)
  | .or p q=>.or (compile a b p) (compile a b q)
  | .implies p q=>.imp (compile a b p) (compile a b q)
  | .allN p=>.all (compile (bindMap a) (liftMap b) p)
  | .someN p=>.some (compile (bindMap a) (liftMap b) p)
  | .allS p=>.all (compile (liftMap a) (bindMap b) p)
  | .someS p=>.some (compile (liftMap a) (bindMap b) p)

/-- Every field is an exact concrete operation law for the source
symbols used by the literal compiler. No truth oracle is included. -/
structure Bridge (P:Structure)(M:Model) where
  num : P.Carrier→M.Num
  str : P.Carrier→M.Str
  mag : M.Num→P.Carrier
  num_onto : Function.Surjective num
  str_onto : Function.Surjective str
  str_inj : Function.Injective str
  mag_inj : Function.Injective mag
  zero_eq : P.func .zero Fin.elim0=mag M.zero
  one_eq : P.func .succ (fun _=>mag M.zero)=mag M.one
  len_num : ∀ x,P.func .len (fun _=>x)=mag (num x)
  len_str : ∀ x,num x=M.length (str x)
  add_eq : ∀ a b,P.func .add ![mag a,mag b]=mag (M.add a b)
  mul_eq : ∀ a b,P.func .mul ![mag a,mag b]=mag (M.mul a b)
  le_eq : ∀ a b,P.le (mag a) (mag b)↔M.le a b
  bit_eq : ∀ a b,P.func bitCode ![b,mag a]=mag M.one↔M.bit a (str b)

def nEnv {P:Structure}{M:Model}(B:Bridge P M){n:Nat}(x:Env P n)(a:Map n):NEnv M:=
  fun j=>B.num (value P (a j) x)
def sEnv {P:Structure}{M:Model}(B:Bridge P M){n:Nat}(x:Env P n)(b:Map n):SEnv M:=
  fun j=>B.str (value P (b j) x)

theorem term_exact {P:Structure}{M:Model}(B:Bridge P M){n:Nat}(x:Env P n)(a b:Map n)(t:NTerm):
    value P (compileTerm a b t) x=B.mag (ATG.TwoSorted.evalTerm M (nEnv B x a) (sEnv B x b) t):=by
  induction t with
  | var j=>exact B.len_num _
  | zero=>
    change P.func .zero (fun j=>value P (Fin.elim0 j) x)=_
    have he:(fun j=>value P (Fin.elim0 j) x)= (Fin.elim0 : Fin 0→P.Carrier):=by
      funext j;exact Fin.elim0 j
    rw [he]
    exact B.zero_eq
  | one=>
    change P.func .succ (fun _=>P.func .zero (fun j=>value P (Fin.elim0 j) x))=_
    have he:(fun j=>value P (Fin.elim0 j) x)= (Fin.elim0 : Fin 0→P.Carrier):=by
      funext j;exact Fin.elim0 j
    rw [he,B.zero_eq]
    exact B.one_eq
  | length j=>exact (B.len_num _).trans (congrArg B.mag (B.len_str _))
  | add t u ht hu=>
    change P.func .add (fun j=>value P (![compileTerm a b t,compileTerm a b u] j) x)=_
    have he:(fun j=>value P (![compileTerm a b t,compileTerm a b u] j) x)=
      ![value P (compileTerm a b t) x,value P (compileTerm a b u) x]:=by
        funext j;cases j using Fin.cases <;> first | rfl | (rename_i k; rw [Fin.eq_zero k]; rfl)
    rw [he,ht,hu];exact B.add_eq _ _
  | mul t u ht hu=>
    change P.func .mul (fun j=>value P (![compileTerm a b t,compileTerm a b u] j) x)=_
    have he:(fun j=>value P (![compileTerm a b t,compileTerm a b u] j) x)=
      ![value P (compileTerm a b t) x,value P (compileTerm a b u) x]:=by
        funext j;cases j using Fin.cases <;> first | rfl | (rename_i k; rw [Fin.eq_zero k]; rfl)
    rw [he,ht,hu];exact B.mul_eq _ _

theorem n_lift {P:Structure}{M:Model}(B:Bridge P M){n:Nat}(x:Env P n)(a:Map n)(y:P.Carrier):
    nEnv B (extend y x) (liftMap a)=nEnv B x a:=by
  funext j;exact congrArg B.num (value_weaken P (a j) x y)
theorem s_lift {P:Structure}{M:Model}(B:Bridge P M){n:Nat}(x:Env P n)(a:Map n)(y:P.Carrier):
    sEnv B (extend y x) (liftMap a)=sEnv B x a:=by
  funext j;exact congrArg B.str (value_weaken P (a j) x y)
theorem n_bind {P:Structure}{M:Model}(B:Bridge P M){n:Nat}(x:Env P n)(a:Map n)(y:P.Carrier):
    nEnv B (extend y x) (bindMap a)=ATG.TwoSorted.push (B.num y) (nEnv B x a):=by
  funext j;cases j with
  | zero=>rfl
  | succ j=>exact congrFun (n_lift B x a y) j
theorem s_bind {P:Structure}{M:Model}(B:Bridge P M){n:Nat}(x:Env P n)(a:Map n)(y:P.Carrier):
    sEnv B (extend y x) (bindMap a)=ATG.TwoSorted.push (B.str y) (sEnv B x a):=by
  funext j;cases j with
  | zero=>rfl
  | succ j=>exact congrFun (s_lift B x a y) j

theorem bound_exact {P:Structure}{M:Model}(B:Bridge P M)(p:Formula):
    ∀ {n:Nat}(x:Env P n)(a b:Map n),
      BinaryPVFOL.Holds P x (compileBound a b p)↔Eval M (nEnv B x a) (sEnv B x b) p:=by
  induction p with
  | falsum=>intros;rfl
  | truth=>intros;simp [compileBound,compile,truth,BinaryPVFOL.Holds,Eval,FullFormula.Holds]
  | eq t u=>intros;simp only [compileBound,BinaryPVFOL.Holds,Eval,term_exact B,B.mag_inj.eq_iff]
  | strEq i j=>intros;simp only [compileBound,BinaryPVFOL.Holds,Eval,sEnv,B.str_inj.eq_iff]
  | le t u=>intros;simp only [compileBound,BinaryPVFOL.Holds,Eval,term_exact B,B.le_eq]
  | bit t j=>
    intro n x a b
    change P.func bitCode (fun k=>value P (![b j,compileTerm a b t] k) x)=value P one x ↔ _
    have he:(fun k=>value P (![b j,compileTerm a b t] k) x)=
      ![value P (b j) x,value P (compileTerm a b t) x]:=by funext k;cases k using Fin.cases <;> first | rfl | (rename_i l; rw [Fin.eq_zero l]; rfl)
    rw [he,term_exact B,show value P one x=B.mag M.one from term_exact B x a b .one]
    exact B.bit_eq _ _
  | not p hp=>intros;simp only [compileBound,BinaryPVFOL.Holds,Eval,hp]
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intros;simp only [compileBound,BinaryPVFOL.Holds,Eval,hp,hq]
  | allLE t p hp=>
    intro n x a b
    simp only [compileBound,BinaryPVFOL.Holds,Eval,hp,n_bind,s_lift,value_weaken,term_exact B]
    have he:∀ y:P.Carrier,value P (len (.var 0)) (extend y x)=B.mag (B.num y):=fun y=>B.len_num y
    simp only [he,B.le_eq]
    constructor
    · intro h v hv;obtain ⟨y,rfl⟩:=B.num_onto v;exact h y hv
    · intro h y hy;exact h _ hy
  | someLE t p hp=>
    intro n x a b
    simp only [compileBound,BinaryPVFOL.Holds,Eval,hp,n_bind,s_lift,value_weaken,term_exact B]
    have he:∀ y:P.Carrier,value P (len (.var 0)) (extend y x)=B.mag (B.num y):=fun y=>B.len_num y
    simp only [he,B.le_eq]
    constructor
    · rintro ⟨y,h⟩;exact ⟨B.num y,h⟩
    · rintro ⟨v,h⟩;obtain ⟨y,rfl⟩:=B.num_onto v;exact ⟨y,h⟩

theorem compile_exact {P:Structure}{M:Model}(B:Bridge P M)(p:FullFormula):
    ∀ {n:Nat}(x:Env P n)(a b:Map n),
      BinaryPVFOL.Holds P x (compile a b p)↔FullFormula.Holds M (nEnv B x a) (sEnv B x b) p:=by
  induction p with
  | bounded p=>exact fun x a b=>bound_exact B p x a b
  | falsum=>intros;rfl
  | truth=>intros;simp [compileBound,compile,truth,BinaryPVFOL.Holds,Eval,FullFormula.Holds]
  | not p hp=>intros;simp only [compile,BinaryPVFOL.Holds,FullFormula.Holds,hp]
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intros;simp only [compile,BinaryPVFOL.Holds,FullFormula.Holds,hp,hq]
  | allN p hp=>
    intros;simp only [compile,BinaryPVFOL.Holds,FullFormula.Holds,hp,n_bind,s_lift]
    constructor
    · intro h v;obtain ⟨y,rfl⟩:=B.num_onto v;exact h y
    · intro h y;exact h _
  | someN p hp=>
    intros;simp only [compile,BinaryPVFOL.Holds,FullFormula.Holds,hp,n_bind,s_lift]
    constructor
    · rintro ⟨y,h⟩;exact ⟨B.num y,h⟩
    · rintro ⟨v,h⟩;obtain ⟨y,rfl⟩:=B.num_onto v;exact ⟨y,h⟩
  | allS p hp=>
    intros;simp only [compile,BinaryPVFOL.Holds,FullFormula.Holds,hp,n_lift,s_bind]
    constructor
    · intro h v;obtain ⟨y,rfl⟩:=B.str_onto v;exact h y
    · intro h y;exact h _
  | someS p hp=>
    intros;simp only [compile,BinaryPVFOL.Holds,FullFormula.Holds,hp,n_lift,s_bind]
    constructor
    · rintro ⟨y,h⟩;exact ⟨B.str y,h⟩
    · rintro ⟨v,h⟩;obtain ⟨y,rfl⟩:=B.str_onto v;exact ⟨y,h⟩

def closed (p:FullFormula):Form 0:=compile (fun _=>z) (fun _=>z) p

#print axioms term_exact
#print axioms n_lift
#print axioms s_lift
#print axioms n_bind
#print axioms s_bind
#print axioms bound_exact
#print axioms compile_exact
end
end ATG.BinaryPVLiteralGrammar
