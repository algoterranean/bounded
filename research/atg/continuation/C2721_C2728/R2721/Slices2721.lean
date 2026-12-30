import Std
namespace R2721
variable {S L U A : Type}

def yesCount (s : List S) (p : S→Bool) := (s.filter p).length

theorem count_split (s : List S) (p : S→Bool) :
    yesCount s p + yesCount s (fun x => !p x)=s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih => cases h:p x <;> simp [yesCount,List.filter,h] at * <;> omega

theorem count_mono (s : List S) (p q : S→Bool)
    (h : ∀ x∈s,p x=true→q x=true) : yesCount s p ≤ yesCount s q := by
  induction s with
  | nil => simp [yesCount]
  | cons x xs ih =>
    have hi := ih (fun x hx => h x (by simp [hx]))
    cases hp:p x <;> cases hq:q x <;> simp_all [yesCount,List.filter] <;>
      first | omega | exact (h x (by simp) hp |>.trans hq.symm |> Bool.noConfusion).elim

/-- If each earlier selected bucket has error fraction below 2/3,
its surviving portion retains more than a third of its seeds. -/
theorem survive_third (s : List S) (err : S→Bool)
    (h : 3*yesCount s err<2*s.length) :
    s.length<3*yesCount s (fun x => !err x) := by
  have he := count_split s err
  omega

/-- Signed advantage without selecting density and bias separately.
On a recognized bucket predict the known complement of C(x);
outside it guess one fixed bit, which is selected by averaging. -/
def hybrid (on : S→Bool) (known random : Bool) (x : S) : Bool :=
  if on x then known else random

theorem score_identity (s : List S) (on H : S→Bool) (known : Bool) :
    yesCount s (fun x => hybrid on known false x==H x) +
    yesCount s (fun x => hybrid on known true x==H x) +
    yesCount s on =
    s.length + 2*yesCount s (fun x => on x && (known==H x)) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases hp:on x <;> cases hh:H x <;> cases known <;>
      simp [yesCount,List.filter,hybrid,hp,hh] at * <;> omega

theorem hybrid_advantage (s : List S) (on H : S→Bool) (known : Bool)
    (h : 3*yesCount s on≤3*yesCount s (fun x=>on x && (known==H x))+
      yesCount s (fun x=>on x && (known==H x))) : -- ≥3/4, convenient stronger threshold
    ∃ r : Bool, 4*yesCount s (fun x=>hybrid on known r x==H x) ≥
      2*s.length+yesCount s on := by
  have he:=score_identity s on H known
  by_cases hr : 4*yesCount s (fun x=>hybrid on known false x==H x) ≥ 2*s.length+yesCount s on
  · exact ⟨false,hr⟩
  · exact ⟨true,by omega⟩

/-- Exact 2/3 threshold used in the Li–Oliveira proof. -/
theorem hybrid_advantage_twoThird (s : List S) (on H : S→Bool) (known : Bool)
    (h : 2*yesCount s on≤3*yesCount s (fun x=>on x && (known==H x))) :
    ∃ r : Bool, 6*yesCount s (fun x=>hybrid on known r x==H x) ≥
      3*s.length+yesCount s on := by
  have he:=score_identity s on H known
  by_cases hr : 6*yesCount s (fun x=>hybrid on known false x==H x) ≥ 3*s.length+yesCount s on
  · exact ⟨false,hr⟩
  · exact ⟨true,by omega⟩

/-- Prior nonerror and current error cannot occur at the same circuit/point
pair under the same seed and chosen g(C). -/
theorem distinct_pairs (value : S→L→Bool) (truth : L→Bool)
    (s : S) (old new : L) (hOld : value s old=truth old) (hNew : value s new≠truth new) :
    old≠new := by intro h; subst new; exact hNew hOld

#print axioms count_split
#print axioms count_mono
#print axioms survive_third
#print axioms score_identity
#print axioms hybrid_advantage
#print axioms hybrid_advantage_twoThird
#print axioms distinct_pairs
end R2721
