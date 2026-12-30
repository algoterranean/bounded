import Reach3118
import Closure3110
import Fallback3094
namespace A3118
open ATG.PaperII A3102 A3110

def descriptorMaps (ds : List (List Circuit)) : List Map :=
  ds.map runTxn

def reachableMenu (n : Nat) (states : List Nat) (pref : Word) : List Word :=
  states.map (fun x=>pref++wordOfMask n x++[true])

/-- The generator enumerates the checked finite common reachable-state set.
    Every actual adaptive history selects only maps of that descriptor.
    Exact actual raw Val and original count modulus, not a new witness game. -/
theorem literal_reachable_count (g : Nat→Word) (h : Nat→Nat→Word)
    (S : Nat→Prop) (hinf : InfiniteOn S) (B : Nat)
    (n : Nat→Nat) (state : Nat→List Nat) (pref : Nat→Word)
    (ds : Nat→List (List Circuit))
    (stable : ∀ m,Closed (descriptorMaps (ds m)) (state m))
    (hMode : ∀ j m,S m→RawParser.verify (g m) (h j m)=true →
      (∃ (start out : Nat) (fs : List Map),
        start∈state m ∧ (∀ f∈fs,f∈descriptorMaps (ds m)) ∧
        run fs start=some out ∧ h j m=pref m++wordOfMask (n m) out++[true]) ∨ m≤B) :
    let menu := fun m=>reachableMenu (n m) (state m) (pref m)
    InfiniteOn (fun m=>S m ∧ RawParser.verify (g m)
      (A3094.picked RawParser.verify g menu m)=true) ∨
    (InfiniteOn (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true) ∧
      CountModulus RawParser.verify h g
        (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true)
        (fun _=>some (B+1))) := by
  dsimp
  apply A3094.fallback_or_count g h _ S B hinf
  intro j m hs hv
  rcases hMode j m hs hv with ⟨start,out,fs,hst,hfs,hr,he⟩|hle
  · left
    obtain ⟨y,hy,hy_mem⟩:=schedule_closed _ _ (stable m) fs hfs start hst
    rw [hr] at hy
    cases hy
    rw [he]
    exact List.mem_map.mpr ⟨_,hy_mem,rfl⟩
  · exact Or.inr hle

#print axioms literal_reachable_count
end A3118
