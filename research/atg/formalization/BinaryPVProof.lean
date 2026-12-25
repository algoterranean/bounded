import BinaryPVFOL

/-! Ordinary classical first-order natural deduction in the literal
formed binary PV language. Substitution uses finite de Bruijn contexts.
The theory contains exactly the source open defining axioms and open
PIND scheme, with arbitrary first-order logic around them. -/
namespace ATG.BinaryPVProof
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms ATG.BinaryPVCompositional
noncomputable section
set_option maxHeartbeats 1000000

abbrev Sub (n m:Nat):=Fin n→Term m

def substTerm {n m:Nat}(s:Sub n m):Term n→Term m
  | .var j=>s j
  | .app f ts=>.app f (fun j=>substTerm s (ts j))

def liftSub {n m:Nat}(s:Sub n m):Sub (n+1) (m+1):=Fin.cases (.var 0) (fun j=>weaken (s j))
def shiftSub (n:Nat):Sub n (n+1):=fun j=>.var j.succ
def plug {n:Nat}(t:Term n):Sub (n+1) n:=Fin.cases t Term.var

def subst {n m:Nat}(s:Sub n m):Form n→Form m
  | .falsum=>.falsum
  | .eq a b=>.eq (substTerm s a) (substTerm s b)
  | .le a b=>.le (substTerm s a) (substTerm s b)
  | .imp a b=>.imp (subst s a) (subst s b)
  | .and a b=>.and (subst s a) (subst s b)
  | .or a b=>.or (subst s a) (subst s b)
  | .not a=>.not (subst s a)
  | .all a=>.all (subst (liftSub s) a)
  | .some a=>.some (subst (liftSub s) a)

def up {n:Nat}(p:Form n):Form (n+1):=subst (shiftSub n) p
def instanceOf {n:Nat}(p:Form (n+1))(t:Term n):Form n:=subst (plug t) p

def envSub (M:Structure){n m:Nat}(x:Env M m)(s:Sub n m):Env M n:=fun j=>value M (s j) x

theorem value_subst (M:Structure):{n m:Nat}→(s:Sub n m)→(t:Term n)→(x:Env M m)→
    value M (substTerm s t) x=value M t (envSub M x s)
  | _,_,_,.var _,_=>rfl
  | _,_,s,.app f ts,x=>by
    change M.func f _=M.func f _
    congr 1;funext j;exact value_subst M s (ts j) x

theorem env_lift (M:Structure){n m:Nat}(s:Sub n m)(x:Env M m)(y:M.Carrier):
    envSub M (extend y x) (liftSub s)=extend y (envSub M x s):=by
  funext j
  cases j using Fin.cases
  · rfl
  · exact value_weaken M _ _ _

theorem holds_subst (M:Structure){n:Nat}(p:Form n):
    ∀ {m:Nat}(s:Sub n m)(x:Env M m),Holds M x (subst s p)↔Holds M (envSub M x s) p:=by
  induction p with
  | falsum=>intros;rfl
  | eq a b | le a b=>intros;simp only [subst,Holds,value_subst]
  | imp a b ha hb | and a b ha hb | or a b ha hb=>intros;simp only [subst,Holds,ha,hb]
  | not a ha=>intros;simp only [subst,Holds,ha]
  | all a ha | some a ha=>intros;simp only [subst,Holds,ha,env_lift]

theorem holds_up (M:Structure){n:Nat}(p:Form n)(x:Env M n)(y:M.Carrier):
    Holds M (extend y x) (up p)↔Holds M x p:=by
  rw [up,holds_subst]
  rfl

theorem holds_instance (M:Structure){n:Nat}(p:Form (n+1))(t:Term n)(x:Env M n):
    Holds M x (instanceOf p t)↔Holds M (extend (value M t x) x) p:=by
  rw [instanceOf,holds_subst]
  have he:envSub M x (plug t)=extend (value M t x) x:=by
    funext j;cases j using Fin.cases <;>rfl
  rw [he]

def validContext (M:Structure){n:Nat}(x:Env M n)(Γ:List (Form n)):Prop:=
  ∀ p∈Γ,Holds M x p

def pindBase {n:Nat}(p:OpenFormula (n+1)):Form n:=instanceOf (embedOpen p) z
def pindParent {n:Nat}(p:OpenFormula (n+1)):Form (n+1):=
  subst (Fin.cases (ms (.var 0) one) (fun j=>.var j.succ)) (embedOpen p)
def pind {n:Nat}(p:OpenFormula (n+1)):Form n:=
  .imp (pindBase p) (.imp (.all (.imp (pindParent p) (embedOpen p))) (.all (embedOpen p)))

inductive Ax : {n:Nat}→Form n→Prop where
  | base (p:OpenFormula 2)(h:p∈basic12):Ax (embedOpen p)
  | term {n:Nat}(t:Term n):Ax (embedOpen (termAxiom t))
  | notation {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(p:OpenFormula (n+1))
      (h:p∈notationAxioms g h0 h1 b):Ax (embedOpen p)
  | induction {n:Nat}(p:OpenFormula (n+1)):Ax (pind p)

inductive Derives : {n:Nat}→List (Form n)→Form n→Prop where
  | hyp {n:Nat}{Γ:List (Form n)}{p:Form n}:p∈Γ→Derives Γ p
  | ax {n:Nat}{Γ:List (Form n)}{p:Form n}:Ax p→Derives Γ p
  | weak {n:Nat}{Γ Δ:List (Form n)}{p:Form n}:(∀ q∈Γ,q∈Δ)→Derives Γ p→Derives Δ p
  | sub {n m:Nat}{Γ:List (Form n)}{p:Form n}(s:Sub n m):Derives Γ p→Derives (Γ.map (subst s)) (subst s p)
  | falseE {n:Nat}{Γ:List (Form n)}{p:Form n}:Derives Γ .falsum→Derives Γ p
  | impI {n:Nat}{Γ:List (Form n)}{p q:Form n}:Derives (p::Γ) q→Derives Γ (.imp p q)
  | impE {n:Nat}{Γ:List (Form n)}{p q:Form n}:Derives Γ (.imp p q)→Derives Γ p→Derives Γ q
  | andI {n:Nat}{Γ:List (Form n)}{p q:Form n}:Derives Γ p→Derives Γ q→Derives Γ (.and p q)
  | andL {n:Nat}{Γ:List (Form n)}{p q:Form n}:Derives Γ (.and p q)→Derives Γ p
  | andR {n:Nat}{Γ:List (Form n)}{p q:Form n}:Derives Γ (.and p q)→Derives Γ q
  | orL {n:Nat}{Γ:List (Form n)}{p q:Form n}:Derives Γ p→Derives Γ (.or p q)
  | orR {n:Nat}{Γ:List (Form n)}{p q:Form n}:Derives Γ q→Derives Γ (.or p q)
  | orE {n:Nat}{Γ:List (Form n)}{p q r:Form n}:Derives Γ (.or p q)→Derives (p::Γ) r→Derives (q::Γ) r→Derives Γ r
  | notI {n:Nat}{Γ:List (Form n)}{p:Form n}:Derives (p::Γ) .falsum→Derives Γ (.not p)
  | notE {n:Nat}{Γ:List (Form n)}{p:Form n}:Derives Γ (.not p)→Derives Γ p→Derives Γ .falsum
  | dne {n:Nat}{Γ:List (Form n)}{p:Form n}:Derives Γ (.not (.not p))→Derives Γ p
  | allI {n:Nat}{Γ:List (Form n)}{p:Form (n+1)}:Derives (Γ.map up) p→Derives Γ (.all p)
  | allE {n:Nat}{Γ:List (Form n)}{p:Form (n+1)}(t:Term n):Derives Γ (.all p)→Derives Γ (instanceOf p t)
  | exI {n:Nat}{Γ:List (Form n)}{p:Form (n+1)}(t:Term n):Derives Γ (instanceOf p t)→Derives Γ (.some p)
  | exE {n:Nat}{Γ:List (Form n)}{p:Form (n+1)}{q:Form n}:Derives Γ (.some p)→Derives (p::Γ.map up) (up q)→Derives Γ q
  | eqRefl {n:Nat}{Γ:List (Form n)}(a:Term n):Derives Γ (.eq a a)
  | eqReplace {n:Nat}{Γ:List (Form n)}(p:Form (n+1))(a b:Term n):
      Derives Γ (.eq a b)→Derives Γ (instanceOf p a)→Derives Γ (instanceOf p b)

theorem context_cons (M:Structure){n:Nat}{x:Env M n}{Γ:List (Form n)}{p:Form n}
    (hp:Holds M x p)(hΓ:validContext M x Γ):validContext M x (p::Γ):=by
  intro q hq;rcases List.mem_cons.mp hq with rfl|h
  · exact hp
  · exact hΓ q h

theorem context_up (M:Structure){n:Nat}{x:Env M n}{Γ:List (Form n)}
    (hΓ:validContext M x Γ)(y:M.Carrier):validContext M (extend y x) (Γ.map up):=by
  intro q hq
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hq
  exact (holds_up M r x y).mpr (hΓ r hr)

theorem sound (M:Structure)(hAx:∀ {n:Nat}(p:Form n),Ax p→∀ x:Env M n,Holds M x p)
    {n:Nat}{Γ:List (Form n)}{p:Form n}(h:Derives Γ p):
    ∀ x:Env M n,validContext M x Γ→Holds M x p:=by
  classical
  induction h with
  | hyp hp=>intro x hΓ;exact hΓ _ hp
  | ax hp=>intro x _;exact hAx _ hp x
  | weak hsub _ ih=>intro x hΓ;exact ih x (fun q hq=>hΓ q (hsub q hq))
  | sub s _ ih=>
    intro x hΓ
    apply (holds_subst M _ _ _).mpr
    apply ih
    intro q hq
    exact (holds_subst M q s x).mp (hΓ _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
  | falseE _ ih=>intro x hΓ;exact (ih x hΓ).elim
  | impI _ ih=>intro x hΓ hp;exact ih x (context_cons M hp hΓ)
  | impE _ _ ihp ihq=>intro x hΓ;exact ihp x hΓ (ihq x hΓ)
  | andI _ _ ihp ihq=>intro x hΓ;exact ⟨ihp x hΓ,ihq x hΓ⟩
  | andL _ ih=>intro x hΓ;exact (ih x hΓ).1
  | andR _ ih=>intro x hΓ;exact (ih x hΓ).2
  | orL _ ih=>intro x hΓ;exact Or.inl (ih x hΓ)
  | orR _ ih=>intro x hΓ;exact Or.inr (ih x hΓ)
  | orE _ _ _ ih0 ih1 ih2=>
    intro x hΓ
    rcases ih0 x hΓ with ha|hb
    · exact ih1 x (context_cons M ha hΓ)
    · exact ih2 x (context_cons M hb hΓ)
  | notI _ ih=>intro x hΓ hp;exact ih x (context_cons M hp hΓ)
  | notE _ _ ihp ihq=>intro x hΓ;exact ihp x hΓ (ihq x hΓ)
  | dne _ ih=>intro x hΓ;exact Classical.byContradiction (ih x hΓ)
  | allI _ ih=>intro x hΓ y;exact ih (extend y x) (context_up M hΓ y)
  | allE t _ ih=>intro x hΓ;exact (holds_instance M _ t x).mpr (ih x hΓ (value M t x))
  | exI t _ ih=>intro x hΓ;exact ⟨value M t x,(holds_instance M _ t x).mp (ih x hΓ)⟩
  | exE _ _ ih0 ih1=>
    intro x hΓ
    obtain ⟨y,hy⟩:=ih0 x hΓ
    exact (holds_up M _ x y).mp (ih1 (extend y x) (context_cons M hy (context_up M hΓ y)))
  | eqRefl=>intros;rfl
  | eqReplace p a b _ _ ih0 ih1=>
    intro x hΓ
    apply (holds_instance M p b x).mpr
    have hp: Holds M (extend (value M a x) x) p:=(holds_instance M p a x).mp (ih1 x hΓ)
    have he:value M a x=value M b x:=ih0 x hΓ
    rwa [he] at hp

#print axioms value_subst
#print axioms env_lift
#print axioms holds_subst
#print axioms holds_up
#print axioms holds_instance
#print axioms context_cons
#print axioms context_up
#print axioms sound
end
end ATG.BinaryPVProof
