import Closure3110
import Fallback3094
namespace A3110
open A3102 ATG.PaperII

def wordMenu (n off : Nat) (bs : List Nat) (p : Word) : List Word :=
  (affineWords n off bs).map (fun x=>p++x++[true])

/-- Exact actual raw fallback and CountModulus, now with a list of
    checked *nonlinear* transactions, arbitrary actual history and
    arbitrarily many paid updates. Each transaction may leave the
    coset internally; the full evaluated transaction guard suffices. -/
theorem actual_nonlinear_fallback (g : Nat→Word) (h : Nat→Nat→Word)
    (S : Nat→Prop) (hinf : InfiniteOn S) (B : Nat)
    (n off : Nat→Nat) (bs : Nat→List Nat) (pref : Nat→Word)
    (actualMode : ∀ j m,S m→RawParser.verify (g m) (h j m)=true →
      (∃ (start out : Nat) (ts : List (List Circuit)),
        InCoset (off m) (bs m) start ∧
        (∀ t∈ts,txnGuard (off m) (bs m) t=true) ∧
        runSchedule ts start=some out ∧
        h j m=pref m++wordOfMask (n m) out++[true]) ∨ m≤B) :
    let menu := fun m=>wordMenu (n m) (off m) (bs m) (pref m)
    InfiniteOn (fun m=>S m ∧ RawParser.verify (g m)
      (A3094.picked RawParser.verify g menu m)=true) ∨
    (InfiniteOn (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true) ∧
      CountModulus RawParser.verify h g
        (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true)
        (fun _=>some (B+1))) := by
  dsimp
  apply A3094.fallback_or_count g h _ S B hinf
  intro j m hs hv
  rcases actualMode j m hs hv with ⟨start,out,ts,hstart,hguard,hr,he⟩|hle
  · left
    obtain ⟨y,hy,hcy⟩ := checked_schedule _ _ ts hguard start hstart
    rw [hr] at hy
    cases hy
    rw [he]
    apply List.mem_map.mpr
    exact ⟨_,affine_words_cover _ _ _ hcy,rfl⟩
  · exact Or.inr hle

#print axioms actual_nonlinear_fallback
end A3110
