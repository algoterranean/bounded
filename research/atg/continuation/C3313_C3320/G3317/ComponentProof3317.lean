import Std
namespace G3317

abbrev Lit := Nat × Bool
abbrev Clause := Lit → Prop

def pos (v : Nat) : Lit := (v,true)
def neg (v : Nat) : Lit := (v,false)
def Sub (C D : Clause) : Prop := ∀l,C l → D l
def sat (a : Nat → Bool) (C : Clause) : Prop := ∃l,C l ∧ a l.1 = l.2
def resolve (C D : Clause) (v : Nat) : Clause :=
  fun l => (C l ∧ l ≠ pos v) ∨ (D l ∧ l ≠ neg v)

-- A partial assignment deletes false literals and satisfied clauses.
def satisfied (a : Nat → Option Bool) (C : Clause) : Prop :=
  ∃l,C l ∧ a l.1 = some l.2
def restrict (a : Nat → Option Bool) (C : Clause) : Clause :=
  fun l => C l ∧ a l.1 = none

inductive Deriv (base : Clause → Prop) : Clause → Prop
| initial {C} : base C → Deriv base C
| weaken {C D} : Deriv base C → Sub C D → Deriv base D
| res {C D} (v : Nat) : Deriv base C → Deriv base D →
    C (pos v) → D (neg v) → Deriv base (resolve C D v)

def within (owner : Nat → Nat) (i : Nat) (C : Clause) : Prop :=
  ∀l,C l → owner l.1=i

theorem derivSound {base:Clause→Prop} {C:Clause} (h:Deriv base C)
    (a:Nat→Bool)(hb:∀E,base E→sat a E):sat a C:=by
  induction h with
  | initial h => exact hb _ h
  | @weaken C D _ hs ih => obtain ⟨l,hl,ha⟩:=ih; exact ⟨l,hs l hl,ha⟩
  | res v _ _ _ _ ih ih' =>
    obtain ⟨l,hl,ha⟩:=ih
    obtain ⟨r,hr,hb⟩:=ih'
    by_cases he:l=pos v
    · subst l
      have hrne:r≠neg v:=by
        intro h; subst r
        change a v=true at ha
        change a v=false at hb
        rw [ha] at hb
        contradiction
      exact ⟨r,Or.inr ⟨hr,hrne⟩,hb⟩
    · exact ⟨l,Or.inl ⟨hl,he⟩,ha⟩

theorem localResolve {owner:Nat→Nat} {i j:Nat} {C D:Clause} (v:Nat)
    (hc:within owner i C)(hd:within owner j D)(hp:C (pos v))(hn:D (neg v)):
    i=j ∧ within owner i (resolve C D v):=by
  have hi:=hc _ hp
  have hj:=hd _ hn
  change owner v=i at hi
  change owner v=j at hj
  have he:i=j:=hi.symm.trans hj
  refine ⟨he,?_⟩
  intro l hl
  rcases hl with ⟨hl,_⟩|⟨hl,_⟩
  · exact hc l hl
  · exact (hd l hl).trans he.symm

theorem weakeningRefine {a:Nat→Option Bool} {C D E:Clause}
    (hs:Sub C D)(h:Sub E (restrict a C)):
    Sub E (restrict a D):=
  fun l hl=>⟨hs l (h l hl).1,(h l hl).2⟩

theorem assignedLeftRefine {a:Nat→Option Bool}{C D E:Clause}(v:Nat)
    (ha:a v=some false)(h:Sub E (restrict a C)):
    Sub E (restrict a (resolve C D v)):=by
  intro l hl
  obtain ⟨hc,hu⟩:=h l hl
  refine ⟨Or.inl ⟨hc,?_⟩,hu⟩
  intro he;subst l
  change a v=none at hu
  rw [ha] at hu
  contradiction

theorem assignedRightRefine {a:Nat→Option Bool}{C D E:Clause}(v:Nat)
    (ha:a v=some true)(h:Sub E (restrict a D)):
    Sub E (restrict a (resolve C D v)):=by
  intro l hl
  obtain ⟨hc,hu⟩:=h l hl
  refine ⟨Or.inr ⟨hc,?_⟩,hu⟩
  intro he;subst l
  change a v=none at hu
  rw [ha] at hu
  contradiction

theorem missingLeftRefine {a:Nat→Option Bool}{C D E:Clause}(v:Nat)
    (hp:¬E (pos v))(h:Sub E (restrict a C)):
    Sub E (restrict a (resolve C D v)):=by
  intro l hl
  obtain ⟨hc,hu⟩:=h l hl
  refine ⟨Or.inl ⟨hc,?_⟩,hu⟩
  intro he;subst l;exact hp hl

theorem missingRightRefine {a:Nat→Option Bool}{C D E:Clause}(v:Nat)
    (hp:¬E (neg v))(h:Sub E (restrict a D)):
    Sub E (restrict a (resolve C D v)):=by
  intro l hl
  obtain ⟨hc,hu⟩:=h l hl
  refine ⟨Or.inr ⟨hc,?_⟩,hu⟩
  intro he;subst l;exact hp hl

theorem resolveRefine {a:Nat→Option Bool}{C D E F:Clause}(v:Nat)
    (h:Sub E (restrict a C))(h':Sub F (restrict a D)):
    Sub (resolve E F v) (restrict a (resolve C D v)):=by
  intro l hl
  rcases hl with ⟨hl,hn⟩|⟨hl,hn⟩
  · exact ⟨Or.inl ⟨(h l hl).1,hn⟩,(h l hl).2⟩
  · exact ⟨Or.inr ⟨(h' l hl).1,hn⟩,(h' l hl).2⟩

theorem leftUnsatisfied {a:Nat→Option Bool}{C D:Clause}(v:Nat)
    (hp:a v≠some true)(hu:¬satisfied a (resolve C D v)):
    ¬satisfied a C:=by
  rintro ⟨l,hl,ha⟩
  by_cases he:l=pos v
  · subst l;exact hp ha
  · exact hu ⟨l,Or.inl ⟨hl,he⟩,ha⟩

theorem rightUnsatisfied {a:Nat→Option Bool}{C D:Clause}(v:Nat)
    (hp:a v≠some false)(hu:¬satisfied a (resolve C D v)):
    ¬satisfied a D:=by
  rintro ⟨l,hl,ha⟩
  by_cases he:l=neg v
  · subst l;exact hp ha
  · exact hu ⟨l,Or.inr ⟨hl,he⟩,ha⟩

-- For every unsatisfied original proof row produce a subclause supported
-- in exactly one active component and derived only from that component.
-- No cross-component or weakening inference is needed in the new proof.
theorem componentRestriction {base:Clause→Prop}{C:Clause}
    (proof:Deriv base C)(a:Nat→Option Bool)
    (owner:Nat→Nat)(localBase:Nat→Clause→Prop)
    (initial:∀E,base E→¬satisfied a E →
      ∃i,localBase i (restrict a E) ∧ within owner i (restrict a E))
    (hu:¬satisfied a C):
    ∃i E,Deriv (localBase i) E ∧ within owner i E ∧ Sub E (restrict a C):=by
  classical
  induction proof with
  | initial h =>
    obtain ⟨i,hb,hw⟩:=initial _ h hu
    exact ⟨i,_,Deriv.initial hb,hw,fun _ h=>h⟩
  | @weaken C D _ hs ih =>
    have h:¬satisfied a C:=by
      rintro ⟨l,hl,ha⟩
      exact hu ⟨l,hs l hl,ha⟩
    obtain ⟨i,E,hd,hw,hsub⟩:=ih h
    exact ⟨i,E,hd,hw,weakeningRefine hs hsub⟩
  | res v _ _ _ _ ih ih' =>
    cases hv:a v with
    | some b =>
      cases b
      · obtain ⟨i,E,hd,hw,hsub⟩:=ih (leftUnsatisfied v (by simp [hv]) hu)
        exact ⟨i,E,hd,hw,assignedLeftRefine v hv hsub⟩
      · obtain ⟨i,E,hd,hw,hsub⟩:=ih' (rightUnsatisfied v (by simp [hv]) hu)
        exact ⟨i,E,hd,hw,assignedRightRefine v hv hsub⟩
    | none =>
      obtain ⟨i,E,hd,hw,hsub⟩:=ih (leftUnsatisfied v (by simp [hv]) hu)
      obtain ⟨j,F,hf,hfw,hfsub⟩:=ih' (rightUnsatisfied v (by simp [hv]) hu)
      by_cases hp:E (pos v)
      · by_cases hn:F (neg v)
        · obtain ⟨he,hww⟩:=localResolve v hw hfw hp hn
          subst j
          exact ⟨i,_,Deriv.res v hd hf hp hn,hww,resolveRefine v hsub hfsub⟩
        · exact ⟨j,F,hf,hfw,missingRightRefine v hn hfsub⟩
      · exact ⟨i,E,hd,hw,missingLeftRefine v hp hsub⟩

-- Component output is truly UNSAT, so its label cannot have a preimage.
theorem componentMissing {base:Clause→Prop}
    (proof:Deriv base (fun _=>False))(a:Nat→Option Bool)
    (owner:Nat→Nat)(localBase:Nat→Clause→Prop)
    (initial:∀E,base E→¬satisfied a E →
      ∃i,localBase i (restrict a E) ∧ within owner i (restrict a E))
    (present:Nat→Prop)
    (lift:∀i,present i→∃full:Nat→Bool,∀E,localBase i E→sat full E):
    ∃i,¬present i:=by
  obtain ⟨i,E,hd,_,hs⟩:=componentRestriction proof a owner localBase initial (by
    rintro ⟨l,h,_⟩;exact h)
  refine ⟨i,?_⟩
  intro hp
  obtain ⟨full,hfull⟩:=lift i hp
  obtain ⟨l,hl,_⟩:=derivSound hd full hfull
  exact (hs l hl).1

-- Sparse support version is already semantic; no cut or proof DAG needed.
theorem directMissing {I B:Type}(label:I→B)(present:B→Prop)
    (a:I→Prop)(affine:(I→Prop)→Prop)(ha:affine a)
    (h:∀b,affine b→(∀i,b i→present (label i))→False):
    ∃i,a i ∧ ¬present (label i):=by
  classical
  apply Classical.byContradiction;intro hn
  apply h a ha
  intro i hi
  apply Classical.byContradiction;intro hm
  exact hn ⟨i,hi,hm⟩

#print axioms derivSound
#print axioms localResolve
#print axioms weakeningRefine
#print axioms assignedLeftRefine
#print axioms assignedRightRefine
#print axioms missingLeftRefine
#print axioms missingRightRefine
#print axioms resolveRefine
#print axioms leftUnsatisfied
#print axioms rightUnsatisfied
#print axioms componentRestriction
#print axioms componentMissing
#print axioms directMissing
end G3317
