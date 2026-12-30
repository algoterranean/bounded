import Quotient3142
import Fallback3094
namespace A3142
open ATG.PaperII

/-- Exact original raw fallback and CountModulus using only forward
    simulation of actual legal receipt histories for safety. The
    every-fiber path lifting theorem separately gives exact range when
    actually certified. Summary acceptance/output factoring explicit. -/
theorem summary_fallback_count {H S A : Type}
    (g : Nat→Word) (h : Nat→Nat→Word) (mask : Nat→Prop) (hinf : InfiniteOn mask)
    (limit : Nat) (actual : Nat→H→A→H→Prop)
    (abstractStep : Nat→S→A→S→Prop) (sigma : Nat→H→S)
    (states : Nat→List S) (accept : Nat→S→Bool) (emit : Nat→S→Word)
    (forward : ∀ m x a y,actual m x a y→
      abstractStep m (sigma m x) a (sigma m y))
    (closed : ∀ m s,s∈states m→∀ a t,abstractStep m s a t→t∈states m)
    (actualMode : ∀ j m,mask m→RawParser.verify (g m) (h j m)=true →
      (∃ (start finish : H) (ws : List A),
        sigma m start∈states m ∧ Path (actual m) start ws finish ∧
        accept m (sigma m finish)=true ∧ h j m=emit m (sigma m finish)) ∨
      m≤limit) :
    let menu := fun m=>((states m).filter (accept m)).map (emit m)
    InfiniteOn (fun m=>mask m ∧ RawParser.verify (g m)
      (A3094.picked RawParser.verify g menu m)=true) ∨
    (InfiniteOn (fun m=>mask m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true) ∧
      CountModulus RawParser.verify h g
        (fun m=>mask m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true)
        (fun _=>some (limit+1))) := by
  dsimp
  apply A3094.fallback_or_count g h _ mask limit hinf
  intro j m hs hv
  rcases actualMode j m hs hv with ⟨start,finish,ws,hst,hpath,ha,he⟩|hle
  · left
    have hp := project_path (actual m) (abstractStep m) (sigma m) (forward m) hpath
    have hm := closed_path _ _ (closed m) hp hst
    rw [he]
    exact List.mem_map.mpr ⟨sigma m finish,List.mem_filter.mpr ⟨hm,ha⟩,rfl⟩
  · exact Or.inr hle

#print axioms summary_fallback_count
end A3142
