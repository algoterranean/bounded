import Reflection3030
namespace A3030
open A3014 A3022
open ATG.PaperII.RealizedOpen2418
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
noncomputable section

/-- Exact strict polynomially bounded alias atom, with all ordinary FP
    names supplied by A3014. -/
def aliasAtom {n:Nat}(M:Structure)(x:Env M n)(t:ATerm allCobham n)(p:AOpen allCobham (n+1)):Prop:=
  ∃ w:M.Carrier,M.le w (aliasValue allCobham M t x)∧aliasHolds allCobham M (extend w x) p

theorem alias_atom_exact {n:Nat}(M:Structure)(x:Env M n)(t:ATerm allCobham n)(p:AOpen allCobham (n+1)):
    Holds M x (bEmbed (.someLE (translateTerm allCobham t) (.openF (translateOpen allCobham p))))↔
      aliasAtom M x t p:=by
  rw [some_sem,translate_value]
  simp only [aliasAtom,bEmbed,translate_holds_open]

inductive AliasBH (n:Nat):Type
  | atom:ATerm allCobham n→AOpen allCobham (n+1)→AliasBH n
  | not:AliasBH n→AliasBH n
  | and:AliasBH n→AliasBH n→AliasBH n
  | or:AliasBH n→AliasBH n→AliasBH n
  | imp:AliasBH n→AliasBH n→AliasBH n

def aliasBHTranslate {n:Nat}:AliasBH n→BH n
  | .atom t p=>.atom (translateTerm allCobham t) (translateOpen allCobham p)
  | .not p=>.not (aliasBHTranslate p)
  | .and p q=>.and (aliasBHTranslate p) (aliasBHTranslate q)
  | .or p q=>.or (aliasBHTranslate p) (aliasBHTranslate q)
  | .imp p q=>.imp (aliasBHTranslate p) (aliasBHTranslate q)

def aliasBHHolds {n:Nat}(M:Structure)(x:Env M n):AliasBH n→Prop
  | .atom t p=>aliasAtom M x t p
  | .not p=>¬aliasBHHolds M x p
  | .and p q=>aliasBHHolds M x p ∧ aliasBHHolds M x q
  | .or p q=>aliasBHHolds M x p ∨ aliasBHHolds M x q
  | .imp p q=>aliasBHHolds M x p → aliasBHHolds M x q

theorem alias_bh_exact {n:Nat}(M:Structure)(x:Env M n)(p:AliasBH n):
    Holds M x (bhEmbed (aliasBHTranslate p))↔aliasBHHolds M x p:=by
  induction p with
  | atom t p=>exact alias_atom_exact M x t p
  | not p hp=>simp only [aliasBHTranslate,bhEmbed,Holds,aliasBHHolds,hp]
  | and p q hp hq=>simp only [aliasBHTranslate,bhEmbed,Holds,aliasBHHolds,hp,hq]
  | or p q hp hq=>simp only [aliasBHTranslate,bhEmbed,Holds,aliasBHHolds,hp,hq]
  | imp p q hp hq=>simp only [aliasBHTranslate,bhEmbed,Holds,aliasBHHolds,hp,hq]

theorem alias_bh_theory (M:Structure)(h:BHTheory M){n:Nat}(p:AliasBH n)
    (hp:∀ x:Args n,aliasBHHolds standardStructure x p):
    ∀ x:Env M n,aliasBHHolds M x p:=by
  intro x
  apply (alias_bh_exact M x p).mp
  exact h _ (fun y=>(alias_bh_exact standardStructure y p).mpr (hp y)) x

theorem alias_tfnp_theory (M:Structure)(h:BHTheory M){n:Nat}(t:ATerm allCobham n)(p:AOpen allCobham (n+1))
    (hp:∀ x:Args n,aliasAtom standardStructure x t p):
    ∀ x:Env M n,aliasAtom M x t p :=
  alias_bh_theory M h (.atom t p) hp

#print axioms alias_atom_exact
#print axioms alias_bh_exact
#print axioms alias_bh_theory
#print axioms alias_tfnp_theory
end
end A3030
