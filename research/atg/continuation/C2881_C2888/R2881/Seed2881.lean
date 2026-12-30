import PaperII
namespace R2881
open ATG.PaperII

def oneHot {K : Nat} (z : Fin K→Bool) : Prop :=
  ∃ i,∀ j,z j=true ↔ j=i
def seedMatches {K : Nat} {S : Type}
    (code : Fin K→S) (s : S) (z : Fin K→Bool) : Prop :=
  ∀ i,z i=true→code i=s

theorem onehot_seed_unique {K : Nat} {S : Type} (code : Fin K→S)
    (inj : ∀ i j,code i=code j→i=j) (s : S) (z w : Fin K→Bool)
    (hz : oneHot z) (hw : oneHot w)
    (hsz : seedMatches code s z) (hsw : seedMatches code s w) : z=w := by
  obtain ⟨i,hi⟩:=hz
  obtain ⟨j,hj⟩:=hw
  have h := inj i j ((hsz i ((hi i).mpr rfl)).trans (hsw j ((hj j).mpr rfl)).symm)
  subst j
  funext l
  have hiff : z l=true ↔ w l=true := (hi l).trans (hj l).symm
  cases hzl:z l <;> cases hwl:w l <;> simp [hzl,hwl] at hiff ⊢

-- Per-seed extraction is allowed arbitrary choices on impossible seeds,
-- but all satisfying projected vectors must be recovered on their seed.
theorem seed_menu_cover {S V : Type} (A : S→V→Prop) (seeds : List S)
    (extract : S→V) (h : ∀ s v,A s v→extract s=v) :
    ∀ s v,s∈seeds→A s v→v∈seeds.map extract := by
  intro s v hs hv
  exact List.mem_map.mpr ⟨s,hs,h s v hv⟩

theorem actual_select_from_seed {S : Type} (F : Word) (A : S→Word→Prop)
    (seeds : List S) (extract : S→Word)
    (h : ∀ s v,A s v→extract s=v)
    (Satisfies : ∃ s v,s∈seeds ∧ A s v ∧ RawParser.verify F v=true) :
    ∃ w,(seeds.map extract).find? (RawParser.verify F)=some w ∧
      RawParser.verify F w=true := by
  obtain ⟨s,v,hs,hv,hw⟩:=Satisfies
  have hm:=seed_menu_cover A seeds extract h s v hs hv
  cases he:(seeds.map extract).find? (RawParser.verify F) with
  | none=>
    have hn:∀ w∈seeds.map extract,RawParser.verify F w=false := by
      simpa [List.find?_eq_none] using he
    have hh:=hn v hm
    rw [hw] at hh
    contradiction
  | some w=>exact ⟨w,rfl,List.find?_some he⟩

-- Exact ordinary clause rule turning two opposing shared-seed
-- implications into cross-index exclusion.
abbrev Lit := Nat×Bool
def resolv (a b : List Lit) (p : Nat) :=
  (a.filter (·!=(p,true))) ++ (b.filter (·!=(p,false)))

theorem cross_resolve (i j p : Nat) (hj : j≠p) :
    resolv [(i,false),(p,true)] [(j,false),(p,false)] p =
    [(i,false),(j,false)] := by
  simp [resolv,hj]

-- Given exact cross-side equality implications, the two genuine
-- selector-link clauses eliminate the offending difference selector.
theorem eliminate_diff_selector (left right sel : Nat)
    (h1 : left≠right) (h2 : sel≠left) (h3 : sel≠right) :
    resolv (resolv [(sel,false),(left,true)] [(left,false),(right,true)] left)
      [(sel,false),(right,false)] right =
      [(sel,false),(sel,false)] := by
  simp [resolv,h1,h2,h3]

-- One fiber gives ≤1 projected value even when its hidden source
-- assignment is not unique; selecting any source witness isn't needed.
theorem singleton_fiber {S V : Type} (A : S→V→Prop)
    (hu : ∀ s x y,A s x→A s y→x=y)
    (seed : S) (candidate : V) (h : A seed candidate) :
    ∀ z,A seed z→z=candidate :=
  fun z hz=>hu seed z candidate hz h

#print axioms onehot_seed_unique
#print axioms seed_menu_cover
#print axioms actual_select_from_seed
#print axioms cross_resolve
#print axioms eliminate_diff_selector
#print axioms singleton_fiber
end R2881
