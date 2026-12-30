import PaperII
namespace ATG.DP2678
open ATG.PaperII
set_option linter.unusedSimpArgs false
abbrev V := Nat→Bool

def holds (a : V) (c : List Literal) : Bool := c.any (fun l=>a l.zeroBasedName == l.positive)
def body (a : V) (F : CNF) : Prop := ∀ c∈F,holds a c=true

def noVar (k : Nat) (F : CNF) : Prop := ∀ c∈F,∀ l∈c,l.zeroBasedName≠k

def upd (a : V) (k : Nat) (v : Bool) : V := fun i=>if i=k then v else a i

def source (k : Nat) (p n u : CNF) : CNF :=
  u ++ p.map (fun c=>(⟨k,true⟩:Literal)::c) ++ n.map (fun c=>(⟨k,false⟩:Literal)::c)
def elim (p n u : CNF) : CNF := u ++ p.flatMap (fun c=>n.map (c++·))
def pick (a : V) (p : CNF) : Bool := !(p.all (holds a))

theorem holds_update (a : V) (k : Nat) (v : Bool) (c : List Literal)
    (h : ∀l∈c,l.zeroBasedName≠k) : holds (upd a k v) c=holds a c := by
  induction c with
  | nil=>rfl
  | cons l c ih=>
    have hh := h l (by simp)
    have hi := ih (fun x hx=>h x (by simp [hx]))
    simp only [holds,List.any_cons] at hi ⊢
    rw [hi]
    simp [upd,hh]

theorem resolvent_left (p n u : CNF) (c : List Literal) (d : List Literal)
    (hc:c∈p) (hd:d∈n) : c++d∈elim p n u := by
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨d,hd,rfl⟩⟩)

/-- Actual resolution back-substitution: one uniformly calculated bit
extends every assignment satisfying the full resolvent list. -/
theorem dp_back (k : Nat) (p n u : CNF) (a : V)
    (hp : noVar k p) (hn : noVar k n) (hu : noVar k u)
    (h : body a (elim p n u)) : body (upd a k (pick a p)) (source k p n u) := by
  intro c hc
  simp only [source,List.mem_append,List.mem_map] at hc
  rcases hc with (hc | ⟨q,hq,rfl⟩) | ⟨q,hq,rfl⟩
  · rw [holds_update a k _ c (hu c hc)]
    exact h c (List.mem_append_left _ hc)
  · simp only [holds,List.any_cons,upd,if_pos rfl,BEq.beq]
    change ((pick a p)==true || holds (upd a k (pick a p)) q)=true
    rw [holds_update a k _ q (hp q hq)]
    cases hb : pick a p
    · have hall : p.all (holds a)=true := by
        simpa [pick] using hb
      simp [hb,(List.all_eq_true.mp hall) q hq]
    · simp [hb]
  · simp only [holds,List.any_cons,upd,if_pos rfl,BEq.beq]
    change ((pick a p)==false || holds (upd a k (pick a p)) q)=true
    rw [holds_update a k _ q (hn q hq)]
    cases hb : pick a p
    · simp [hb]
    · have hall : p.all (holds a)=false := by simpa [pick] using hb
      have hex : ∃ c∈p, holds a c=false := by
        apply Classical.byContradiction
        intro hno
        have hh : p.all (holds a)=true := List.all_eq_true.mpr (fun c hc=>by
          cases hval:holds a c
          · exact False.elim (hno ⟨c,hc,hval⟩)
          · rfl)
        rw [hall] at hh
        contradiction
      obtain ⟨c,hc,hf⟩ := hex
      have hh := h (c++q) (resolvent_left p n u c q hc hq)
      rw [show holds a (c++q)=(holds a c || holds a q) by simp [holds,List.any_append],hf] at hh
      simpa [hb] using hh

theorem dp_forward (k : Nat) (p n u : CNF) (a : V)
    (h : body a (source k p n u)) : body a (elim p n u) := by
  intro c hc
  simp only [elim,List.mem_append,List.mem_flatMap,List.mem_map] at hc
  rcases hc with hc|⟨q,hq,r,hr,rfl⟩
  · exact h c (by simp [source,hc])
  · have hq' := h ((⟨k,true⟩:Literal)::q) (by simp [source,hq])
    have hr' := h ((⟨k,false⟩:Literal)::r) (by simp [source,hr])
    cases hk:a k
    · have hh : holds a q=true := by simpa [holds,hk] using hq'
      simp [holds,List.any_append,show q.any (fun l=>a l.zeroBasedName==l.positive)=true from hh]
    · have hh : holds a r=true := by simpa [holds,hk] using hr'
      simp [holds,List.any_append,show r.any (fun l=>a l.zeroBasedName==l.positive)=true from hh]

#print axioms holds_update
#print axioms resolvent_left
#print axioms dp_back
#print axioms dp_forward
end ATG.DP2678
