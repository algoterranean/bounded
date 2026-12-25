import PaperIMFVIntervalPrefix
import PaperIIICNExponentStd

/-! Literal bounded numeric path-digit graph. One base-2, base-4, or
base-8 digit is read via an actual bounded exponent graph and Euclidean
quotient/remainder, not an additional word or arithmetic primitive. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNExponentStd
noncomputable section
set_option maxHeartbeats 1500000

def powerDigit (B : Nat) (cap x e z : E) : P :=
  NativeFormula.and (lt z (numeral B))
    (existsN cap fun p=>NativeFormula.and (GraphAt cnExp e p)
      (existsN x fun a=>existsN p fun r=>
        NativeFormula.and (lt r p) (eq x (add (mul (add (mul a (numeral B)) z) p) r))))

def digitGraph (B : Nat) : Formula := powerDigit B (free 0) (free 1) (free 2) (free 3) 0

def digitEnv (cap x e z : Nat) : NEnv listModel :=
  fun i=>if i=0 then cap else if i=1 then x else if i=2 then e else z

theorem digit_graph_relation (B cap x e z : Nat) (s : SEnv listModel) :
    Eval listModel (digitEnv cap x e z) s (digitGraph B) ↔
      z<B∧∃ p≤cap,p=2^e∧∃ a≤x,∃ r≤p,r<p∧x=(a*B+z)*p+r := by
  simp only [digitGraph,powerDigit,NativeFormula.and,existsN,lt,eq,free,add,mul,numeral,Eval,evalTerm,
    digitEnv,push,listModel,eval_natTerm_expanded,Nat.one_ne_zero,if_false,if_true,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,
    show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide]
  constructor
  · rintro ⟨⟨hz,hzne⟩,p,hp,hgraph,a,ha,r,hr,⟨hR,hne⟩,he⟩
    change z≤B at hz
    change z≠B at hzne
    change r≤p at hR
    change r≠p at hne
    refine ⟨by omega,p,hp,?_,a,ha,r,hr,by omega,he⟩
    exact (cnExp_standard_exact _ _ s).mp ((graphAt_eval _ _ _ _ _ _ _).mp hgraph)
  · rintro ⟨hz,p,hp,hpow,a,ha,r,hr,hR,he⟩
    exact ⟨⟨hz.le,hz.ne⟩,p,hp,(graphAt_eval _ _ _ _ _ _ _).mpr ((cnExp_standard_exact _ _ s).mpr hpow),
      a,ha,r,hr,⟨hR.le,hR.ne⟩,he⟩

theorem digit_graph_exact (B cap x e z : Nat) (hB:0<B) (s : SEnv listModel) :
    Eval listModel (digitEnv cap x e z) s (digitGraph B) ↔
      2^e≤cap∧z=(x/2^e)%B := by
  rw [digit_graph_relation]
  constructor
  · rintro ⟨hz,p,hp,rfl,a,ha,r,hr,hr',he⟩
    refine ⟨hp,?_⟩
    have hdiv:x/2^e=a*B+z := by
      rw [he,Nat.mul_comm (a*B+z) (2^e),Nat.mul_add_div (Nat.two_pow_pos e),Nat.div_eq_of_lt hr',Nat.add_zero]
    rw [hdiv,Nat.mul_comm a B,Nat.mul_add_mod,Nat.mod_eq_of_lt hz]
  · rintro ⟨hp,rfl⟩
    let p:=2^e
    let a:=x/p/B
    let r:=x%p
    have hp0:0<p:=Nat.two_pow_pos e
    have ha:a≤x := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hr:r<p := Nat.mod_lt _ hp0
    have hz:x/p%B<B := Nat.mod_lt _ hB
    have hdiv:x/p=a*B+x/p%B := by
      have h:=Nat.mod_add_div (x/p) B
      change x/p%B+B*a=x/p at h
      rw [Nat.mul_comm] at h;omega
    have he:x=(a*B+x/p%B)*p+r := by
      have h:=Nat.mod_add_div x p
      change r+p*(x/p)=x at h
      rw [hdiv,Nat.mul_comm p] at h;omega
    exact ⟨hz,p,hp,rfl,a,ha,r,hr.le,hr,he⟩

#print axioms digit_graph_relation
#print axioms digit_graph_exact
end
end PaperI.MFV
