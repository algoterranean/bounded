import Std
namespace FiniteGame2643

/-- Finite dialogue with deterministic query computations from preceding
responses. A teacher that cannot find a legal capped response at some
query stops; this does not assert a general Herbrand extraction axiom. -/
def run {Q A : Type} (default : A)
    (ask : Nat → List A → Q) (teacher : Q → Option A) :
    Nat → Nat → List A → List (Q × Option A)
  | 0,_,_ => []
  | k+1,i,prior =>
    let q := ask i prior
    let a := teacher q
    (q,a)::run default ask teacher k (i+1) (prior++[a.getD default])

def totalize {Q A : Type} (default : A) (teacher : Q → Option A) :
    Q → Option A := fun q=>some ((teacher q).getD default)

theorem teacher_run_totalization {Q A : Type} (d : A)
    (ask : Nat → List A → Q) (teacher : Q → Option A) (k i : Nat) (prior : List A) :
    run d ask (totalize d teacher) k i prior =
      (run d ask teacher k i prior).map (fun qa=>(qa.1,some (qa.2.getD d))) := by
  induction k generalizing i prior with
  | zero => rfl
  | succ k ih =>
    simp only [run,totalize,Option.getD_some,List.map_cons,ih]

/-- If every total teacher response function has a winning query for the
finite student, an actual capped partial teacher cannot produce legal
responses at every query. Totalizing unused/failed replies is legitimate;
all successful replies are unchanged. -/
theorem capped_teacher_failure {Q A : Type} (d : A) (ask : Nat → List A → Q)
    (teacher : Q → Option A) (r : Nat) (legal : Q → A → Prop)
    (win : ∀ g : Q→A, ∃ qa∈run d ask (fun q=>some (g q)) r 0 [],
      ¬ legal qa.1 (qa.2.getD d))
    (good : ∀ q a,teacher q=some a → legal q a) :
    ∃ qa∈run d ask teacher r 0 [],qa.2=none := by
  obtain ⟨qa,hqa,hbad⟩ := win (fun q=>(teacher q).getD d)
  change qa∈run d ask (totalize d teacher) r 0 [] at hqa
  rw [teacher_run_totalization] at hqa
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hqa
  have eq : qa = (b.1,some (b.2.getD d)) := he.symm
  have hn : b.2=none := by
    cases h : b.2 with
    | none => rfl
    | some a =>
      exfalso
      have hrun : ∀ k i prior q ans,
          (q,ans)∈run d ask teacher k i prior → teacher q=ans := by
        intro k
        induction k with
        | zero => simp [run]
        | succ k ih =>
          intro i prior q ans hm
          simp only [run,List.mem_cons] at hm
          rcases hm with he|he
          · have hq : q=ask i prior := congrArg Prod.fst he
            have ha : ans=teacher (ask i prior) := congrArg Prod.snd he
            rw [hq,ha]
          · exact ih _ _ _ _ he
      have hh : teacher b.1=some a := (hrun _ _ _ _ _ hb).trans h
      apply hbad
      simpa [eq,h] using good b.1 a hh
  exact ⟨b,hb,hn⟩

/-- The fixed number of rounds multiplies log-resource exponent factors.
The real asymptotic statement uses c(n) and a fixed standard r. -/
theorem round_growth (L : Nat→Nat) (B : Nat)
    (h : ∀ i,L (i+1)≤B*L i) :
    ∀ r,L r≤B^r*L 0 := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      L (r+1) ≤ B*L r := h r
      _ ≤ B*(B^r*L 0) := Nat.mul_le_mul_left B ih
      _ = B^(r+1)*L 0 := by rw [Nat.pow_succ]; ac_rfl

#print axioms teacher_run_totalization
#print axioms capped_teacher_failure
#print axioms round_growth
end FiniteGame2643
