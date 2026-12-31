import Std
namespace ATG.Extension3227

/-- The explicit tagged checker for a fixed finite diagram.
The left branch is the new locally justified proof, the right a
previous sound complete checker. All data are charged to the word. -/
def tagged {F X R:Type} (delta:X→Prop) (out:X→F) (old:F→R→Prop)
    (f:F) : X ⊕ R → Prop
  | .inl x => delta x ∧ out x=f
  | .inr r => old f r

theorem tagged_sound {F X R:Type} (delta:X→Prop) (out:X→F)
    (old:F→R→Prop) (bad:F→Prop)
    (soundD:∀ x,delta x→¬bad (out x))
    (soundO:∀ f r,old f r→¬bad f) :
    ∀ f r,tagged delta out old f r→¬bad f := by
  intro f r h
  cases r with
  | inl x =>
    obtain ⟨hx,he⟩:=h
    rw [←he]
    exact soundD x hx
  | inr p => exact soundO f p h

theorem tagged_complete {F X R:Type} (delta:X→Prop) (out:X→F)
    (old:F→R→Prop) (bad:F→Prop)
    (complete:∀ f,¬bad f→∃ r,old f r) :
    ∀ f,¬bad f→∃ r,tagged delta out old f r := by
  intro f h
  obtain ⟨r,hr⟩:=complete f h
  exact ⟨.inr r,hr⟩

theorem tagged_diagram {F X R:Type} (delta:X→Prop) (out:X→F)
    (old:F→R→Prop) (x:X) (h:delta x) :
    tagged delta out old (out x) (.inl x) :=
  ⟨h,rfl⟩

/- Pure logic of the extension criterion. The actual finite-diagram
compactness argument is external and supplies 'diagram'. Every fixed
standard verifier is sound in, and its accepted record persists across,
all admissible extensions; 'persist' states precisely that consequence. -/
section
variable {M F P:Type}
variable (has:M→F→Prop) (ext:M→M→Prop)
variable (bad:M→F→Prop) (cert:P→M→F→Prop)

def canFalsify (m:M)(f:F) : Prop := ∃ n,ext m n ∧ bad n f

def allAbsent (m:M)(f:F) : Prop := ∀ p,¬cert p m f

theorem extension_criterion
    (persist:∀ p m n f,ext m n→cert p m f→¬bad n f)
    (diagram:∀ m f,has m f→¬canFalsify ext bad m f→∃ p,cert p m f)
    (m:M)(f:F)(h:has m f) :
    canFalsify ext bad m f ↔ allAbsent cert m f := by
  constructor
  · rintro ⟨n,he,hb⟩ p hp
    exact persist p m n f he hp hb
  · intro ha
    apply Classical.byContradiction
    intro hn
    obtain ⟨p,hp⟩:=diagram m f h hn
    exact ha p hp

/-- A fixed checker captures exactly extension-invariant negative
truth iff it contains every ordinary proof domain in those models. -/
theorem single_checker_criterion
    (persist:∀ p m n f,ext m n→cert p m f→¬bad n f)
    (diagram:∀ m f,has m f→¬canFalsify ext bad m f→∃ p,cert p m f)
    (q:P) :
    (∀ m f,has m f→¬cert q m f→canFalsify ext bad m f) ↔
    (∀ p m f,has m f→cert p m f→cert q m f) := by
  constructor
  · intro h p m f hm hp
    apply Classical.byContradiction
    intro hn
    have he:=h m f hm hn
    exact (extension_criterion has ext bad cert persist diagram m f hm).mp he p hp
  · intro h m f hm hn
    apply (extension_criterion has ext bad cert persist diagram m f hm).mpr
    intro p hp
    exact hn (h p m f hm hp)

theorem immutable_obstruction
    (persist:∀ p m n f,ext m n→cert p m f→¬bad n f)
    (q p:P)(m:M)(f:F)(hp:cert p m f)(hq:¬cert q m f) :
    ¬cert q m f ∧ ¬canFalsify ext bad m f := by
  refine ⟨hq,?_⟩
  rintro ⟨n,he,hb⟩
  exact persist p m n f he hp hb
end

#print axioms tagged_sound
#print axioms tagged_complete
#print axioms tagged_diagram
#print axioms extension_criterion
#print axioms single_checker_criterion
#print axioms immutable_obstruction
end ATG.Extension3227
