import Std
namespace ATG.Macro3348

abbrev Grid := Nat→Nat
abbrev Tape := Nat→Fin 5→Fin 3
abbrev Heads := Fin 5→Nat

def addr(c:Nat)(i:Fin 5)(j:Fin 3):Nat:=1+15*c+3*i.val+j.val

theorem addr_unique(c d:Nat)(i k:Fin 5)(j l:Fin 3)
    (h:addr c i j=addr d k l): c=d ∧ i=k ∧ j=l := by
  have hi:=i.isLt;have hk:=k.isLt;have hj:=j.isLt;have hl:=l.isLt
  unfold addr at h
  have hc:c=d:=by omega
  have hik:i.val=k.val:=by omega
  have hjl:j.val=l.val:=by omega
  exact ⟨hc,Fin.ext hik,Fin.ext hjl⟩

def hi(t:Fin 3):Nat:=t.val/2
def lo(t:Fin 3):Nat:=t.val%2

def datum(t:Tape)(h:Heads)(c:Nat)(i:Fin 5)(j:Fin 3):Nat:=
  if j.val=0 then hi (t c i) else if j.val=1 then lo (t c i)
  else if h i=c then 1 else 0

def Inv(g:Grid)(t:Tape)(h:Heads):Prop:=
  ∀ c i j, g (addr c i j)=datum t h c i j

def updTape(t:Tape)(c:Nat)(i:Fin 5)(v:Fin 3):Tape:=
  fun d k=>if d=c ∧ k=i then v else t d k

def updHead(h:Heads)(i:Fin 5)(p:Nat):Heads:=
  fun k=>if k=i then p else h k

/-- Final effects of the literal whigh/wlow writes and marker moves.
    The new marker takes priority when old and new positions coincide
    (stay or left clamp). All other addresses preserved. -/
def change(g:Grid)(c:Nat)(i:Fin 5)(v:Fin 3)(p:Nat):Grid:=
  fun a=>if a=addr c i 0 then hi v
    else if a=addr c i 1 then lo v
    else if a=addr p i 2 then 1
    else if a=addr c i 2 then 0
    else g a

theorem change_exact(g:Grid)(t:Tape)(h:Heads)(i:Fin 5)(v:Fin 3)(p:Nat)
    (H:Inv g t h):
    Inv (change g (h i) i v p) (updTape t (h i) i v) (updHead h i p) := by
  intro c k j
  have h0 : addr c k j=addr (h i) i 0 ↔ c=h i ∧ k=i ∧ j=0 := by
    constructor
    · exact addr_unique c (h i) k i j 0
    · rintro ⟨rfl,rfl,rfl⟩;rfl
  have h1 : addr c k j=addr (h i) i 1 ↔ c=h i ∧ k=i ∧ j=1 := by
    constructor
    · exact addr_unique c (h i) k i j 1
    · rintro ⟨rfl,rfl,rfl⟩;rfl
  have h2 : addr c k j=addr p i 2 ↔ c=p ∧ k=i ∧ j=2 := by
    constructor
    · exact addr_unique c p k i j 2
    · rintro ⟨rfl,rfl,rfl⟩;rfl
  have h3 : addr c k j=addr (h i) i 2 ↔ c=h i ∧ k=i ∧ j=2 := by
    constructor
    · exact addr_unique c (h i) k i j 2
    · rintro ⟨rfl,rfl,rfl⟩;rfl
  have js:j=0∨j=1∨j=2 := by
    have hj:=j.isLt
    have hv:j.val=0∨j.val=1∨j.val=2:=by omega
    rcases hv with hv|hv|hv
    · exact Or.inl (Fin.ext hv)
    · exact Or.inr (Or.inl (Fin.ext hv))
    · exact Or.inr (Or.inr (Fin.ext hv))
  simp only [change,h0,h1,h2,h3,H c k j]
  by_cases hk:k=i
  · subst k
    rcases js with rfl|rfl|rfl
    · by_cases hc:c=h i <;> simp [datum,updTape,hc]
    · by_cases hc:c=h i <;> simp [datum,updTape,hc]
    · by_cases hp:c=p <;> by_cases hc:c=h i <;> simp [datum,updHead,hp,hc,eq_comm] <;> omega
  · rcases js with rfl|rfl|rfl <;> simp [datum,updTape,updHead,hk]

/-- Symbol pair decoding at the old flag recovers exact source trit. -/
theorem read_exact(g:Grid)(t:Tape)(h:Heads)(i:Fin 5)(H:Inv g t h):
    2*g (addr (h i) i 0)+g (addr (h i) i 1)=(t (h i) i).val := by
  rw [H (h i) i 0,H (h i) i 1]
  simp [datum,hi,lo]
  omega

/-- A prior track's update cannot alter a different source track's read. -/
theorem other_track(g:Grid)(c p d:Nat)(i k:Fin 5)(j:Fin 3)(v:Fin 3)(hk:k≠i):
    change g c i v p (addr d k j)=g (addr d k j) := by
  have h0:addr d k j≠addr c i 0:=fun h=>hk (addr_unique d c k i j 0 h).2.1
  have h1:addr d k j≠addr c i 1:=fun h=>hk (addr_unique d c k i j 1 h).2.1
  have h2:addr d k j≠addr p i 2:=fun h=>hk (addr_unique d p k i j 2 h).2.1
  have h3:addr d k j≠addr c i 2:=fun h=>hk (addr_unique d c k i j 2 h).2.1
  simp [change,h0,h1,h2,h3]

#print axioms addr_unique
#print axioms change_exact
#print axioms read_exact
#print axioms other_track
end ATG.Macro3348
