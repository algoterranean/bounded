import LengthCut2803
import MixedWire2819

namespace Z2819
open ATG.PaperII Filter Set

def joinChecker (P Q:Checker)(F z:Word):Bool:=
  match z with
  | []=>false
  | false::w=>P F w
  | true::w=>Q F w

theorem join_payload (P Q:Checker)(F z:Word)(h:joinChecker P Q F z=true):
    ∃p,p.length≤z.length∧(P F p=true∨Q F p=true):=by
  cases z with
  | nil=>simp [joinChecker] at h
  | cons b w=>cases b with
    | false=>exact ⟨w,by simp,Or.inl h⟩
    | true=>exact ⟨w,by simp,Or.inr h⟩

theorem join_lower (P Q:Checker)(F:Word)(bound:Nat)
    (hp:∀p,p.length≤bound→P F p=false)
    (hq:∀q,q.length≤bound→Q F q=false)
    (z:Word)(hz:z.length≤bound):joinChecker P Q F z=false:=by
  cases he:joinChecker P Q F z
  · rfl
  · obtain ⟨w,hw,hh⟩:=join_payload P Q F z he
    have hlen:=Nat.le_trans hw hz
    rcases hh with h|h
    · rw [hp w hlen] at h;contradiction
    · rw [hq w hlen] at h;contradiction

-- Both single-prime domains and their real tagged sum fail in the same
-- full length cut containing the actual mixed reference proof.
theorem common_omission
    (M P Q:Checker)(F mproof:Nat→Word)(base:Nat→Nat)(U:Ultrafilter Nat)
    (hU:(U:Filter Nat)≤atTop)(hb:∀m,1≤base m)
    (href:Z2803.LengthCut List.length base U mproof)
    (hF:Z2803.LengthCut List.length base U F)
    (hM:{m|M (F m) (mproof m)=true}∈U)
    (hardP:∀m z,z.length≤base m^m→P (F m) z=false)
    (hardQ:∀m z,z.length≤base m^m→Q (F m) z=false):
    (∃ z,Z2803.LengthCut List.length base U z∧{m|M (F m) (z m)=true}∈U) ∧
    (∀ z,Z2803.LengthCut List.length base U z→{m|P (F m) (z m)=true}∉U) ∧
    (∀ z,Z2803.LengthCut List.length base U z→{m|Q (F m) (z m)=true}∉U) ∧
    (∀ z,Z2803.LengthCut List.length base U z→{m|joinChecker P Q (F m) (z m)=true}∉U):=by
  refine ⟨⟨mproof,href,hM⟩,?_,?_,?_⟩
  · intro z hz
    exact Z2803.cut_failure List.length base U hU hb (fun m z=>P (F m) z=true)
      (fun m q h hq=>by dsimp at hq;rw [hardP m q h] at hq;contradiction) z hz
  · intro z hz
    exact Z2803.cut_failure List.length base U hU hb (fun m z=>Q (F m) z=true)
      (fun m q h hq=>by dsimp at hq;rw [hardQ m q h] at hq;contradiction) z hz
  · intro z hz
    exact Z2803.cut_failure List.length base U hU hb (fun m z=>joinChecker P Q (F m) z=true)
      (fun m q h hq=>by dsimp at hq;rw [join_lower P Q (F m) _ (hardP m) (hardQ m) q h] at hq;contradiction) z hz

-- Uniform-index variant requires a truly common bound across ALL indexes;
-- a separate fixed-index theorem cannot be substituted for this premise.
theorem uniform_omission {I:Type}(Q:I→Checker)(F:Nat→Word)
    (base:Nat→Nat)(U:Ultrafilter Nat)(hU:(U:Filter Nat)≤atTop)
    (hb:∀m,1≤base m)
    (hard:∀m i z,z.length≤base m^m→Q i (F m) z=false)
    (z:Nat→Word)(hz:Z2803.LengthCut List.length base U z)(index:Nat→I):
    {m|Q (index m) (F m) (z m)=true}∉U:=by
  exact Z2803.cut_failure List.length base U hU hb (fun m z=>Q (index m) (F m) z=true)
    (fun m q h hq=>by dsimp at hq;rw [hard m (index m) q h] at hq;contradiction) z hz

#print axioms join_payload
#print axioms join_lower
#print axioms common_omission
#print axioms uniform_omission
end Z2819
