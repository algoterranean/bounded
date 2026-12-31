import ComposeSyntax3622
import BinaryPVNamedPower
import BinaryPVSelect
namespace G3630
open G3510 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms
noncomputable section
set_option maxHeartbeats 3000000

-- Small actual bare proof toolkit, parallel to the old D2042/D2050
-- original source. No import of the later ProofWithIND replacement.
theorem instantiateWeaken {n:Nat}(t:Term n):(a:Term n)→
    substTerm (plug t) (weaken a)=a
  | .var j=>rfl
  | .app f ts=>by
    change Term.app f _=Term.app f _
    congr 1;funext j;exact instantiateWeaken t (ts j)

theorem subOne {n m:Nat}(s:Sub n m):substTerm s one=one:=by
  change Term.app (.succ:Code 1) _=Term.app .succ _
  congr 1;funext j;exact sub_zero3622 _
theorem subTwo {n m:Nat}(s:Sub n m):substTerm s two=two:=by
  change Term.app (.succ:Code 1) _=Term.app .succ _
  congr 1;funext j;exact subOne _

theorem bareWeak {n:Nat}{Γ:List (Form n)}{p:Form n}(h:Derives [] p):Derives Γ p:=
  Derives.weak (by simp) h

theorem weakCons {n:Nat}{Γ:List (Form n)}{p:Form n}(q:Form n)(h:Derives Γ p):Derives (q::Γ) p:=
  Derives.weak (fun _ hm=>List.mem_cons_of_mem _ hm) h

theorem eqSym {n:Nat}{Γ:List (Form n)}{a b:Term n}(h:Derives Γ (.eq a b)):
    Derives Γ (.eq b a):=by
  let p:Form (n+1):=.eq (.var 0) (weaken a)
  have he:instanceOf p a=.eq a a:=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  have hf:instanceOf p b=.eq b a:=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  rw [←hf]
  apply Derives.eqReplace p a b h
  rw [he];exact Derives.eqRefl a

theorem eqTrans {n:Nat}{Γ:List (Form n)}{a b c:Term n}(h:Derives Γ (.eq a b))(k:Derives Γ (.eq b c)):
    Derives Γ (.eq a c):=by
  let p:Form (n+1):=.eq (weaken a) (.var 0)
  have he:instanceOf p b=.eq a b:=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  have hf:instanceOf p c=.eq a c:=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  rw [←hf];apply Derives.eqReplace p b c k; rwa [he]

theorem leReplaceL {n:Nat}{Γ:List (Form n)}{a b c:Term n}(h:Derives Γ (.eq a b))(k:Derives Γ (.le a c)):
    Derives Γ (.le b c):=by
  let p:Form (n+1):=.le (.var 0) (weaken c)
  have he:instanceOf p a=.le a c:=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  have hf:instanceOf p b=.le b c:=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  rw [←hf];apply Derives.eqReplace p a b h; rwa [he]

theorem leReplaceR {n:Nat}{Γ:List (Form n)}{a b c:Term n}(h:Derives Γ (.eq a b))(k:Derives Γ (.le c a)):
    Derives Γ (.le c b):=by
  let p:Form (n+1):=.le (weaken c) (.var 0)
  have he:instanceOf p a=.le c a:=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  have hf:instanceOf p b=.le c b:=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  rw [←hf];apply Derives.eqReplace p a b h; rwa [he]

def app1 {n:Nat}(f:Code 1)(a:Term n):Term n:=.app f (fun _=>a)
def app2 {n:Nat}(f:Code 2)(a b:Term n):Term n:=.app f ![a,b]

theorem unary_congr {n:Nat}{Γ:List (Form n)}(f:Code 1){a b:Term n}(h:Derives Γ (.eq a b)):
    Derives Γ (.eq (app1 f a) (app1 f b)):=by
  let p:Form (n+1):=.eq (weaken (app1 f a)) (app1 f (.var 0))
  have he:instanceOf p a=.eq (app1 f a) (app1 f a):=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  have hf:instanceOf p b=.eq (app1 f a) (app1 f b):=by unfold p instanceOf subst;rw [instantiateWeaken];rfl
  rw [←hf];apply Derives.eqReplace p a b h;rw [he];exact Derives.eqRefl _

theorem binary_sub3630 {n m:Nat}(s:Sub n m)(f:Code 2)(a b:Term n):
    substTerm s (app2 f a b)=app2 f (substTerm s a) (substTerm s b):=by
  change Term.app f _=Term.app f _
  congr 1;funext j;fin_cases j <;> rfl

theorem binary_congrL {n:Nat}{Γ:List (Form n)}(f:Code 2){a b:Term n}(c:Term n)(h:Derives Γ (.eq a b)):
    Derives Γ (.eq (app2 f a c) (app2 f b c)):=by
  let p:Form (n+1):=.eq (weaken (app2 f a c)) (app2 f (.var 0) (weaken c))
  have he:instanceOf p a=.eq (app2 f a c) (app2 f a c):=by unfold p instanceOf subst;rw [instantiateWeaken,binary_sub3630,instantiateWeaken];rfl
  have hf:instanceOf p b=.eq (app2 f a c) (app2 f b c):=by unfold p instanceOf subst;rw [instantiateWeaken,binary_sub3630,instantiateWeaken];rfl
  rw [←hf];apply Derives.eqReplace p a b h;rw [he];exact Derives.eqRefl _

theorem binary_congrR {n:Nat}{Γ:List (Form n)}(f:Code 2)(a:Term n){b c:Term n}(h:Derives Γ (.eq b c)):
    Derives Γ (.eq (app2 f a b) (app2 f a c)):=by
  let p:Form (n+1):=.eq (weaken (app2 f a b)) (app2 f (weaken a) (.var 0))
  have he:instanceOf p b=.eq (app2 f a b) (app2 f a b):=by unfold p instanceOf subst;rw [instantiateWeaken,binary_sub3630,instantiateWeaken];rfl
  have hf:instanceOf p c=.eq (app2 f a b) (app2 f a c):=by unfold p instanceOf subst;rw [instantiateWeaken,binary_sub3630,instantiateWeaken];rfl
  rw [←hf];apply Derives.eqReplace p b c h;rw [he];exact Derives.eqRefl _

theorem compose_inst3630 {n m:Nat}(t:Term n)(s:Sub n m):
    Derives [] (.eq (.app (.compose t) s) (substTerm s t)):=by
  have h:=Derives.sub s (Derives.ax (Ax.term t):Derives [] (embedOpen (termAxiom t)))
  exact h

-- Genuine bare base-axiom instantiation, not a semantic truth rule.
theorem base_inst3630 {n:Nat}(p:OpenFormula 2)(h:p∈basic12)(s:Sub 2 n):
    Derives [] (embedOpen (openSub s p)):=by
  have hh:=Derives.sub s (Derives.ax (Ax.base p h):Derives [] (embedOpen p))
  simpa only [List.map_nil,open_embed_sub3622] using hh

theorem em3630 {n:Nat}(p:Form n):Derives [] (.or p (.not p)):=by
  apply Derives.dne;apply Derives.notI
  have hp:Derives [.not (.or p (.not p))] (.not p):=by
    apply Derives.notI
    have h1:Derives [p,.not (.or p (.not p))] (.not (.or p (.not p))):=Derives.hyp (by simp)
    have h2:Derives [p,.not (.or p (.not p))] p:=Derives.hyp (by simp)
    exact Derives.notE h1 (Derives.orL h2)
  have h:Derives [.not (.or p (.not p))] (.not (.or p (.not p))):=Derives.hyp (by simp)
  exact Derives.notE h (Derives.orR hp)

#print axioms instantiateWeaken
#print axioms subOne
#print axioms subTwo
#print axioms eqSym
#print axioms eqTrans
#print axioms leReplaceL
#print axioms leReplaceR
#print axioms unary_congr
#print axioms binary_congrL
#print axioms binary_congrR
#print axioms compose_inst3630
#print axioms base_inst3630
#print axioms em3630
end
end G3630
