import TermSubExact2685
namespace ATG.PAResearch.L2685
open PNP.Meta.PA ATG.PAResearch.L2517
set_option maxHeartbeats 2000000
variable {α:Type}

abbrev FormParam (α:Type):=α×Nat×Nat

def formSubNum (s:α→Nat→TS) (p:FormParam α):Option Nat:=
  (decodeDF p.2.2).map (fun f=>gnumDF (substF (s p.1 p.2.1) f))

def children (p:FormParam α):List (FormParam α):=
  let a:=p.1; let d:=p.2.1; let n:=p.2.2
  if n%5=1 then
    match unpair (n/5) with
    | none=>[]
    | some (x,y)=>[(a,d,x),(a,d,y)]
  else if n%5=2 then [(a,d,n/5)]
  else if n%5=3 ∨ n%5=4 then [(a,d+1,n/5)]
  else []

theorem child_decreases {p q:FormParam α} (h:q∈children p):q.2.2<p.2.2:=by
  obtain ⟨a,d,n⟩:=p
  unfold children at h
  dsimp at h
  split at h
  · rename_i h1
    split at h
    · simp at h
    · rename_i x y hu
      have hh:=unpair_lt hu
      have hd:n/5<n:=Nat.div_lt_self (by omega) (by decide)
      simp at h
      rcases h with h|h <;> subst q <;> dsimp <;> omega
  · rename_i h1
    split at h
    · rename_i h2
      simp at h;subst q;dsimp
      exact Nat.div_lt_self (by omega) (by decide)
    · rename_i h2
      split at h
      · rename_i h34
        simp at h;subst q;dsimp
        exact Nat.div_lt_self (by omega) (by decide)
      · simp at h

def formSubEq (s:α→Nat→TS) (a:α) (d n:Nat):Option Nat:=
  (unpair n).bind (fun ab=>map2 0 (substTermNum (fun (_:Unit)=>s a d) () ab.1)
    (substTermNum (fun (_:Unit)=>s a d) () ab.2))

def formSubStep (s:α→Nat→TS) (p:FormParam α) (r:List (Option Nat)):Option Nat:=
  let n:=p.2.2
  if n%5=0 then formSubEq s p.1 p.2.1 (n/5)
  else if n%5=1 then map2 1 (lookup r 0) (lookup r 1)
  else if n%5=2 then (lookup r 0).map (tagU 2)
  else if n%5=3 then (lookup r 0).map (tagU 3)
  else if n%5=4 then (lookup r 0).map (tagU 4)
  else none

theorem formSubStep_exact (s:α→Nat→TS)
    (hs:∀a d,s a (d+1)=under (s a d)) (p:FormParam α):
    formSubStep s p ((children p).map (formSubNum s))=formSubNum s p:=by
  obtain ⟨a,d,n⟩:=p
  unfold formSubStep formSubNum
  dsimp
  rw [decodeDF]
  split
  · rename_i h
    unfold formSubEq
    split
    · rename_i x y hu
      simp only [hu,Option.bind_some]
      unfold map2 substTermNum
      cases decodeTerm x <;> cases decodeTerm y <;> rfl
    · rename_i hu
      simp [hu]
  · rename_i h
    split
    · rename_i h1
      split
      · rename_i x y hu
        simp [children,h1,hu,lookup]
        unfold map2
        cases decodeDF x <;> cases decodeDF y <;> rfl
      · rename_i hu
        simp [children,h1,hu,lookup,map2]
    · rename_i h1
      split
      · rename_i h2
        simp [children,h1,h2,lookup]
        cases decodeDF (n/5) <;> rfl
      · rename_i h2
        split
        · rename_i h3
          simp [children,h1,h2,h3,lookup,hs]
          cases decodeDF (n/5) <;> rfl
        · rename_i h3
          split
          · rename_i h4
            simp [children,h1,h2,h3,h4,lookup,hs]
            cases decodeDF (n/5) <;> rfl
          · rfl

#print axioms child_decreases
#print axioms formSubStep_exact
end ATG.PAResearch.L2685
