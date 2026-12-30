import Product3126
import Fallback3094
namespace A3126
open ATG.PaperII

def productMenu {P X : Type} (states : List (P×X)) (accept : P→Bool)
    (emit : X→Word) : List Word :=
  (states.filter (fun s=>accept s.1)).map (fun s=>emit s.2)

/-- Actual historic marker/Val fallback. A finite product closure over
    coaccessible controller states suffices; actual accepting trace
    labels can be selected from arbitrarily long paid physical history.
    Nonaccepting/off-controller trajectories are not fallback outputs. -/
theorem controller_fallback_count {P X L : Type}
    (g : Nat→Word) (h : Nat→Nat→Word) (S : Nat→Prop) (hinf : InfiniteOn S) (B : Nat)
    (δ : Nat→P→L→Option P) (act : Nat→P→L→X→Option X)
    (live accept : Nat→P→Bool) (alphabet : Nat→List L)
    (states : Nat→List (P×X)) (emit : Nat→X→Word)
    (hLive : ∀ m p,Live (δ m) (fun q=>accept m q=true) p → live m p=true)
    (closed : ∀ m,Closed (trimStep (δ m) (act m) (live m)) (alphabet m) (states m))
    (hMode : ∀ j m,S m→RawParser.verify (g m) (h j m)=true →
      (∃ (start out : P×X) (ws : List L),
        start∈states m ∧ (∀ a∈ws,a∈alphabet m) ∧
        run (productStep (δ m) (act m)) start ws=some out ∧ accept m out.1=true ∧
        h j m=emit m out.2) ∨ m≤B) :
    let menu := fun m=>productMenu (states m) (accept m) (emit m)
    InfiniteOn (fun m=>S m ∧ RawParser.verify (g m)
      (A3094.picked RawParser.verify g menu m)=true) ∨
    (InfiniteOn (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true) ∧
      CountModulus RawParser.verify h g
        (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true)
        (fun _=>some (B+1))) := by
  dsimp
  apply A3094.fallback_or_count g h _ S B hinf
  intro j m hs hv
  rcases hMode j m hs hv with ⟨start,out,ws,hst,hal,hr,ha,he⟩|hle
  · left
    have hm:=accepted_product_membership (δ m) (act m) (live m)
        (fun p=>accept m p=true) (hLive m) (alphabet m) (states m) (closed m)
        start out ws hst hal hr ha
    rw [he]
    apply List.mem_map.mpr
    exact ⟨out,List.mem_filter.mpr ⟨hm,ha⟩,rfl⟩
  · exact Or.inr hle

#print axioms controller_fallback_count
end A3126
