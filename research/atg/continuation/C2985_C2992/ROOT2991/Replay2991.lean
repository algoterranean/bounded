import Std
namespace Replay2991
variable {AQ AR BQ BR : Type}

-- Finite adaptive teacher; each move depends on the complete earlier literal pairs.
def replayA (next : List (AQ × AR) → AQ) (history : List (AQ × AR)) :
    List AR → List (AQ × AR)
  | [] => []
  | z :: zs =>
    let a := next history
    (a,z) :: replayA next (history ++ [(a,z)]) zs

-- Lift B answers on the fly to form exactly the A teacher's own history.
def replayB (next : List (AQ × AR) → AQ) (lift : AQ → BR → AR)
    (history : List (AQ × AR)) : List BR → List (AQ × BR)
  | [] => []
  | z :: zs =>
    let a := next history
    (a,z) :: replayB next lift (history ++ [(a,lift a z)]) zs

def asA (lift : AQ → BR → AR) (p : AQ × BR) : AQ × AR := (p.1,lift p.1 p.2)
def asB (mapReq : AQ → BQ) (p : AQ × BR) : BQ × BR := (mapReq p.1,p.2)

def coherent {Q R : Type} (ps : List (Q × R)) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2

def passing {Q R : Type} (valid : Q → R → Prop) (ps : List (Q × R)) : Prop :=
  ∀ p ∈ ps, valid p.1 p.2

theorem replayB_count (next : List (AQ×AR) → AQ) (lift : AQ → BR → AR)
    (h : List (AQ×AR)) (zs : List BR) :
    (replayB next lift h zs).length = zs.length := by
  induction zs generalizing h with
  | nil => rfl
  | cons z zs ih => simp [replayB,ih]

theorem replayB_matches (next : List (AQ×AR) → AQ) (lift : AQ → BR → AR)
    (h : List (AQ×AR)) (zs : List BR) :
    let ps := (replayB next lift h zs).map (asA lift)
    replayA next h (ps.map Prod.snd) = ps := by
  induction zs generalizing h with
  | nil => rfl
  | cons z zs ih =>
    simpa [replayB,replayA,asA] using congrArg (List.cons (next h,lift (next h) z)) (ih (h ++ [(next h,lift (next h) z)]))

theorem passing_transfer (mapReq : AQ → BQ) (lift : AQ → BR → AR)
    (VA : AQ → AR → Prop) (VB : BQ → BR → Prop)
    (h : ∀ a r, VB (mapReq a) r → VA a (lift a r))
    (ps : List (AQ×BR)) :
    passing VB (ps.map (asB mapReq)) → passing VA (ps.map (asA lift)) := by
  intro hb x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have hbp := hb (asB mapReq p) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact h p.1 p.2 hbp

-- Memoization of complete actual B requests ensures coherence in A even if
-- two different A requests reduce to the same B request.
theorem coherence_transfer (mapReq : AQ → BQ) (lift : AQ → BR → AR)
    (ps : List (AQ×BR)) :
    coherent (ps.map (asB mapReq)) → coherent (ps.map (asA lift)) := by
  intro h p hp q hq he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  have h1 : a.1=b.1 := he
  have h2 : a.2=b.2 := h (asB mapReq a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    (asB mapReq b) (List.mem_map.mpr ⟨b,hb,rfl⟩) (congrArg mapReq h1)
  change lift a.1 a.2 = lift b.1 b.2
  rw [h1,h2]

theorem winning_transfer (next : List (AQ × AR) → AQ)
    (mapReq : AQ → BQ) (lift : AQ → BR → AR)
    (VA : AQ → AR → Prop) (VB : BQ → BR → Prop)
    (htransport : ∀ a z, VB (mapReq a) z → VA a (lift a z))
    (rounds : Nat)
    (winningA : ∀ zs : List AR, zs.length=rounds →
       coherent (replayA next [] zs) → ¬ passing VA (replayA next [] zs)) :
    ∀ zs : List BR, zs.length=rounds →
      coherent ((replayB next lift [] zs).map (asB mapReq)) →
      ¬ passing VB ((replayB next lift [] zs).map (asB mapReq)) := by
  intro zs hlen hcoh hpass
  let ps := replayB next lift [] zs
  let answersA := (ps.map (asA lift)).map Prod.snd
  have hrs : answersA.length=rounds := by
    simp [answersA,ps,replayB_count,hlen]
  have hmatch : replayA next [] answersA = ps.map (asA lift) := replayB_matches next lift [] zs
  apply winningA answersA hrs
  · rw [hmatch]
    exact coherence_transfer mapReq lift ps hcoh
  · rw [hmatch]
    exact passing_transfer mapReq lift VA VB htransport ps hpass

#print axioms replayB_count
#print axioms replayB_matches
#print axioms passing_transfer
#print axioms coherence_transfer
#print axioms winning_transfer
end Replay2991
