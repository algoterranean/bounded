import GuardedResourcePrograms
import GuardedFamilyLower

namespace ATG.GuardedResourcePrograms
open ATG.GuardedGateCompiler ATG.CoordinateResourcePrograms
open ATG.CanonicalStrings ATG.NonstandardStrings ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATG.ResidueCharacterApprox BigOperators
noncomputable section

def hostTarget (B L q n : Nat) : Nat := by
  classical
  exact if h : ∃ t : Nat,n=2^(t^L) then min (2^((Nat.find h)^B)+q) (n+2) else 0

theorem hostTarget_bound (B L q n : Nat) : hostTarget B L q n≤n+2 := by
  unfold hostTarget
  split <;> omega

theorem hostTarget_at {B L q t : Nat} (hL : 0<L) (ht : 2^(t^B)+q≤2^(t^L)+2) :
    hostTarget B L q (2^(t^L))=2^(t^B)+q := by
  classical
  unfold hostTarget
  have he : ∃ s : Nat,2^(t^L)=2^(s^L) := ⟨t,rfl⟩
  rw [dif_pos he]
  have hs := Nat.find_spec he
  have hh := Nat.pow_right_injective (by decide : 2≤2) hs
  have hf : Nat.find he=t := ((Nat.pow_left_inj hL.ne').1 hh).symm
  rw [hf,min_eq_left ht]

def checkedZeroFamily (p q : Nat) (hq : 0<q) (H r : Nat→Nat)
    (hr : ∀ n,r n≤n+2) (t : GProgram)
    (F : Family p H (fun n X w=>rawBit w (getS (run p H n X t)))) :
    Family p H (fun n X (_ : Unit)=>ModLocal q (r n) (trim X) (getS (run p H n X t)) ∧
      rawBit (r n*q) (getS (run p H n X t))) := by
  classical
  let N : Nat→List Bool→Nat→Nat := fun n _ _=>r n
  let S : Nat→List Bool→Nat→List Bool := fun n X j=>if j=0 then trim X else getS (run p H n X t)
  let A : NumF p H N := Family.static (fun n (z : Nat×Nat)=>z.2=r n)
  let U : Family p H (fun n X w=>rawBit w (trim X)) :=
    (Family.input p H).congr (fun n X hx w=>(trim_bit X w).symm)
  let T : StrF p H S := (Family.choose (fun _ (z : Nat×Nat)=>decide (z.1=0))
      (U.reindex (fun _ (z : Nat×Nat)=>z.2)) (F.reindex (fun _ (z : Nat×Nat)=>z.2))).congr (by
    intro n X hx z
    simp only [S,decide_eq_true_eq]; split <;> simp_all)
  let L n := n+2+budget p n t
  have hL : Growth L := growth_add growth_base (budget_growth p t)
  have hn : ∀ n X,X.length≤n+2→∀ j,N n X j≤L n := by
    intro n X hx j; dsimp [N,L]; have := hr n; omega
  have hs : ∀ n X,X.length≤n+2→∀ j,Canon (S n X j) ∧ (S n X j).length≤L n := by
    intro n X hx j
    unfold S
    split
    · exact ⟨trim_canon _,(trim_length X).trans (hx.trans (by dsimp [L]; omega))⟩
    · obtain ⟨hc,hb⟩ := bound_getS (run_bound p H n X hx t)
      exact ⟨hc,hb.trans (by dsimp [L]; omega)⟩
  let E := evalF A T (modFormula q) L hL hn hs
  let E' := E.congr (fun n X hx _=>by
    change ATG.TwoSorted.Eval PaperI.NativeFormula.listModel (fun _=>r n)
      (fun j=>if j=0 then trim X else getS (run p H n X t)) (modFormula q) ↔ _
    exact modFormula_semantics q (r n) (trim X) _ hq)
  exact E'.both (F.reindex (fun n (_ : Unit)=>r n*q))

def familyUnion {p k : Nat} {H : Nat→Nat} {P : Fin k→Nat→List Bool→Unit→Prop}
    (F : ∀ i,Family p H (P i)) : Family p H (fun n X a=>∃ i,P i n X a) where
  gate n a := .any k (fun j=>(F j).gate n a)
  D := Finset.univ.sup (fun j=>(F j).D)+1
  fan n := k+∑ j,(F j).fan n
  growth := growth_add (growth_const k) (ATG.MixedPortfolioLower.growth_sum (fun j=>(F j).fan) (fun j=>(F j).growth))
  depth_ok n a := fun j=>depth_le (Finset.le_sup (f:=fun j=>(F j).D) (Finset.mem_univ j)) _ ((F j).depth_ok n a)
  fan_ok n a := ⟨by omega,fun j=>fan_mono (by
    have h : (F j).fan n≤∑ i,(F i).fan n := Finset.single_le_sum (f:=fun i : Fin k=>(F i).fan n) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
    omega) _ ((F j).fan_ok n a)⟩
  small_ok n a := fun j=>(F j).small_ok n a
  correct n X hx a := by
    change (∃ i,holds p (ATG.GuardedGateCompiler.inputBits X) ((F i).gate n a))↔_
    exact exists_congr (fun i=>(F i).correct n X hx a)

/-- Exact finite simultaneous omission in the actual recursively native-guarded
program grammar, rather than an arbitrary circuit family. H is the literal
bound for all source native-prefix table gates. -/
theorem finite_guarded_portfolio_avoidance (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (C A B L : Nat) (hA : 1≤A) (hAB : A<B) (hBL : B<L) (H : Nat→Nat)
    (hH : ∀ t,1≤t→H (2^(t^L))≤2^(C*t^A)) {k : Nat} (codes : Fin k→GProgram) :
    ∃ t₀,∀ t≥t₀, ∃ X : List Bool, X.length=2^(t^B)+q ∧
      ∀ i : Fin k, ¬ ModLocal q (2^(t^B)+q) (trim X)
        (getS (run p H (2^(t^L)) X (codes i))) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  let r := hostTarget B L q
  let F := familyUnion (fun i : Fin k=>
    checkedZeroFamily p q hq H r (hostTarget_bound B L q) (codes i) (programCompiler p H hp (codes i)).str)
  obtain ⟨t₀,hN⟩ := impossible_guarded_family p q hpq C A B L hA hAB hBL H hH F
  refine ⟨max (max t₀ 2) (q+1),fun t ht=>?_⟩
  have ht0 : t₀≤t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht2 : 2≤t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have hqt : q<t := (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans ht)
  have hlen : 2^(t^B)+q≤2^(t^L)+2 := by
    have h := ATG.GuardedRationalScales.target_guard (b:=1) (e:=1) (B:=B) (L:=L)
      (by omega) hBL (by simpa using hBL) ht2 hqt (by simpa using ht2)
    exact h.1.trans (by omega)
  have hr : r (2^(t^L))=2^(t^B)+q := hostTarget_at (by omega) hlen
  by_contra! h
  apply hN t ht0
  intro X hx
  rw [hr]
  constructor
  · rintro ⟨i,hi,hb⟩
    exact (ATG.MixedPortfolioLower.actual_final_bit q (2^(t^B)+q) hq X _ hi).mp hb
  · intro hz
    obtain ⟨i,hv⟩ := h X hx
    exact ⟨i,hv,(ATG.MixedPortfolioLower.actual_final_bit q (2^(t^B)+q) hq X _ hv).mpr hz⟩

#print axioms hostTarget_at
#print axioms checkedZeroFamily
#print axioms finite_guarded_portfolio_avoidance
end
end ATG.GuardedResourcePrograms
