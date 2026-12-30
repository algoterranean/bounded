import Std
namespace ATG.G2748

variable {A B:Type}
/-- A winning finite source has no complete legal counterexample history.
Every actual returned code can influence later moves. -/
def Wins (g:A→B) (cs:List A):List (List A→B)→Prop
  | []=>False
  | f::fs=>∀ c:A,g c=f cs→Wins g (cs++[c]) fs

structure Stage (A B:Type) where
  ask:List A→B
  recovery:Option (List A→A)

/-- Normalized source substitutes a constructive preimage when supplied,
otherwise leaves the teacher query in place. -/
def ReducedWins (g:A→B) (cs:List A):List (Stage A B)→Prop
  | []=>False
  | s::ss=>match s.recovery with
    | none=>∀ c:A,g c=s.ask cs→ReducedWins g (cs++[c]) ss
    | some r=>ReducedWins g (cs++[r cs]) ss

/-- Recovery obligations need hold only on real reduced trajectories,
not all possible malformed/unused histories. -/
def ValidRecoveries (g:A→B) (cs:List A):List (Stage A B)→Prop
  | []=>True
  | s::ss=>match s.recovery with
    | none=>∀ c:A,g c=s.ask cs→ValidRecoveries g (cs++[c]) ss
    | some r=>g (r cs)=s.ask cs ∧ ValidRecoveries g (cs++[r cs]) ss

theorem prune_sound (g:A→B)(cs:List A)(ss:List (Stage A B))
    (hw:Wins g cs (ss.map Stage.ask))(hv:ValidRecoveries g cs ss):ReducedWins g cs ss:=by
  induction ss generalizing cs with
  | nil=>exact hw
  | cons s ss ih=>
    cases h:s.recovery with
    | none=>
      simp only [ReducedWins,h,ValidRecoveries] at hv ⊢
      intro c hc
      exact ih (cs++[c]) (hw c hc) (hv c hc)
    | some r=>
      simp only [ReducedWins,h,ValidRecoveries] at hv ⊢
      exact ih (cs++[r cs]) (hw _ hv.1) hv.2

/-- Explicitly compute a concrete response prefix if each preceding move
has a source-aware recovery. No promise of target-only inversion. -/
def fill (cs:List A):List (List A→A)→List A
  | []=>cs
  | r::rs=>fill (cs++[r cs]) rs

def filled (g:A→B)(cs:List A):List ((List A→B)×(List A→A))→Prop
  | []=>True
  | (f,r)::ss=>g (r cs)=f cs ∧ filled g (cs++[r cs]) ss

theorem filled_win (g:A→B)(cs:List A)(ss:List ((List A→B)×(List A→A)))(last:List A→B)
    (h:filled g cs ss)(w:Wins g cs ((ss.map Prod.fst)++[last])):
    ∀ c:A,g c≠last (fill cs (ss.map Prod.snd)):=by
  induction ss generalizing cs with
  | nil=>intro c hc;exact w c hc
  | cons s ss ih=>
    cases s with
    | mk f r=>
      exact ih (cs++[r cs]) h.2 (w _ h.1)

-- A normalizer may remove arbitrary guarded moves, including those whose
-- raw payload would encode a large cryptographic menu, by supplying one
-- valid particular response. A known preimage may change later behavior;
-- win is preserved because it was universal over legal responses.
theorem prefix_remove (g:A→B)(cs:List A)(f:List A→B)(r:List A→A)(fs:List (List A→B))
    (h:g (r cs)=f cs)(w:Wins g cs (f::fs)):Wins g (cs++[r cs]) fs:=w _ h

#print axioms prune_sound
#print axioms filled_win
#print axioms prefix_remove
end ATG.G2748
