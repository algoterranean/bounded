import Stages3134
import Fallback3094
namespace A3134
open A3126 ATG.PaperII

/-- Actual original raw fallback-or-count across completed finite
    controller stages, with explicit retained-data boundary relation.
    Final product states alone determine polynomial candidate menu
    whenever their generator-paid list is polynomial. -/
theorem staged_fallback_count {P X L : Type}
    (g : Nat→Word) (h : Nat→Nat→Word) (S : Nat→Prop) (hinf : InfiniteOn S)
    (limit r : Nat) (st : Nat→Nat→Stage P X L)
    (B : Nat→Nat→(P×X)→(P×X)→Prop) (initial : Nat→List (P×X))
    (emit : Nat→X→Word)
    (cert : ∀ m i,i<r+1→Certified (st m i))
    (hInitial : ∀ m a,a∈initial m→a∈(st m 0).states)
    (bc : ∀ m i,i+1<r+1→∀ a∈(st m i).states,
      (st m i).accept a.1=true→∀ b,B m i a b→b∈(st m (i+1)).states)
    (actualMode : ∀ j m,S m→RawParser.verify (g m) (h j m)=true →
      (∃ start finish : Nat→P×X,
        start 0∈initial m ∧
        (∀ i<r+1,Completed (st m i) (start i) (finish i)) ∧
        (∀ i,i+1<r+1→B m i (finish i) (start (i+1))) ∧
        h j m=emit m (finish r).2) ∨ m≤limit) :
    let menu := fun m=> ((st m r).states.filter (fun s=>(st m r).accept s.1)).map
      (fun s=>emit m s.2)
    InfiniteOn (fun m=>S m ∧ RawParser.verify (g m)
      (A3094.picked RawParser.verify g menu m)=true) ∨
    (InfiniteOn (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true) ∧
      CountModulus RawParser.verify h g
        (fun m=>S m ∧ (A3094.findMenu RawParser.verify g menu m).isNone=true)
        (fun _=>some (limit+1))) := by
  dsimp
  apply A3094.fallback_or_count g h _ S limit hinf
  intro j m hs hv
  rcases actualMode j m hs hv with ⟨start,finish,hi,hr,hl,he⟩|hle
  · left
    have hm:=chain_membership (st m) (B m) (r+1) (cert m) (bc m)
      start finish (hInitial m _ hi) hr hl r (by omega)
    have ha: (st m r).accept (finish r).1=true := (hr r (by omega)).1
    rw [he]
    exact List.mem_map.mpr ⟨finish r,List.mem_filter.mpr ⟨hm,ha⟩,rfl⟩
  · exact Or.inr hle

#print axioms staged_fallback_count
end A3134
