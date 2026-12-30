import Std

namespace PrefixCertificate2667

/-- A legal reply is a checked falsifier/short-proof or dummy for an
ineligible proposal. Here the checker is an explicit parameter; no
object-calculus provability is inferred from this local theorem. -/
def Reach {A B : Type} (bad : A → List B → B → Prop) (a : A) : List B → Prop
  | [] => True
  | b :: bs => Reach bad a bs ∧ bad a bs b

def Cofinal {A B : Type} (size : A → Nat)
    (bad : A → List B → B → Prop) (j : Nat) : Prop :=
  ∀ N, ∃ a bs, N ≤ size a ∧ bs.length=j ∧ Reach bad a bs

def Exhaust {A B : Type} (size : A → Nat)
    (bad : A → List B → B → Prop) (j N : Nat) : Prop :=
  ∀ a bs, N ≤ size a → bs.length=j → ¬ Reach bad a bs

theorem cofinal_or_exhaust {A B : Type} (size : A → Nat)
    (bad : A → List B → B → Prop) (j : Nat) :
    Cofinal size bad j ∨ ∃ N, Exhaust size bad j N := by
  classical
  by_cases h : Cofinal size bad j
  · exact Or.inl h
  · right
    apply Classical.byContradiction
    intro hnone
    apply h
    intro N
    apply Classical.byContradiction
    intro hbad
    apply hnone
    exact ⟨N,fun a bs ha hb hr=>hbad ⟨a,bs,ha,hb,hr⟩⟩

theorem terminal_no_reply {A B : Type} (size : A → Nat)
    (bad : A → List B → B → Prop) (j N : Nat)
    (stop : Exhaust size bad (j+1) N) (a : A) (bs : List B)
    (ha : N ≤ size a) (hj : bs.length=j) (hR : Reach bad a bs) :
    ∀ b, ¬ bad a bs b := by
  intro b hb
  apply stop a (b::bs) ha (by simp [hj])
  exact ⟨hR,hb⟩

theorem terminal_hard {A B F P : Type} (size : A → Nat)
    (bad : A → List B → B → Prop) (j N : Nat)
    (stop : Exhaust size bad (j+1) N)
    (proposal : A→List B→F) (eligible taut : A→F→Prop)
    (short : F→P→Prop)
    (ineligibleReply : ∀ a bs, ¬eligible a (proposal a bs) → ∃ b,bad a bs b)
    (falseReply : ∀ a bs, ¬taut a (proposal a bs) → ∃ b,bad a bs b)
    (proofReply : ∀ a bs p, short (proposal a bs) p → ∃ b,bad a bs b)
    (a : A) (bs : List B) (ha : N≤size a) (hj : bs.length=j)
    (hR : Reach bad a bs) :
    eligible a (proposal a bs) ∧ taut a (proposal a bs) ∧
      ∀ p, ¬short (proposal a bs) p := by
  classical
  have none := terminal_no_reply size bad j N stop a bs ha hj hR
  refine ⟨?_,?_,?_⟩
  · apply Classical.byContradiction
    intro h
    obtain ⟨b,hb⟩ := ineligibleReply a bs h
    exact none b hb
  · apply Classical.byContradiction
    intro h
    obtain ⟨b,hb⟩ := falseReply a bs h
    exact none b hb
  · intro p hp
    obtain ⟨b,hb⟩ := proofReply a bs p hp
    exact none b hb

theorem terminal_cofinal {A B F : Type} (size : A→Nat) (flen : F→Nat)
    (bad : A→List B→B→Prop) (proposal : A→List B→F) (j N : Nat)
    (g : Cofinal size bad j)
    (large : ∀ a bs,N≤size a → bs.length=j → Reach bad a bs →
      size a ≤ flen (proposal a bs)) :
    ∀ M, ∃ a bs, N≤size a ∧ bs.length=j ∧ Reach bad a bs ∧
      M≤flen (proposal a bs) := by
  intro M
  obtain ⟨a,bs,h,hh,hr⟩ := g (max M N)
  have hn : N≤size a := by omega
  exact ⟨a,bs,hn,hh,hr,Nat.le_trans (by omega) (large a bs hn hh hr)⟩

/-- A finite family of yes/no status bits with opposite endpoints
always has an adjacent true/false boundary. Not a feasible selector. -/
theorem mixed_boundary (status : Nat→Bool) (n : Nat)
    (h0 : status 0=true) (hn : status n=false) :
    ∃ i, i<n ∧ status i=true ∧ status (i+1)=false := by
  induction n with
  | zero => simp [h0] at hn
  | succ n ih =>
    cases h : status n
    · obtain ⟨i,hi,hy,hf⟩ := ih h
      exact ⟨i,by omega,hy,hf⟩
    · exact ⟨n,by omega,h,hn⟩

/-- Exact no-affordable-boundary certificate: a sound proof of no
joint boundary record and a genuine predecessor witness exclude
every short EF proof of the current negative row. -/
theorem meta_receipt_blocks_row {X W P G : Type}
    (positive : X→W→Prop) (short : X→P→Prop)
    (receipt : G→Prop)
    (metaSound : ∀ g,receipt g → ∀ x w p, positive x w → short x p → False)
    (g : G) (hg : receipt g) (x : X) (w : W) (hw : positive x w) :
    ∀ p, ¬ short x p :=
  fun p hp => metaSound g hg x w p hw hp

theorem mixed_paid_witness_or_hard {W P G : Type}
    (pos : Nat→W→Prop) (short : Nat→P→Prop)
    (receipt : G→Prop)
    (sound : ∀ g,receipt g → ∀ x w p, pos x w → short x p → False)
    (status : Nat→Bool) (n : Nat)
    (h0 : status 0=true) (hn : status n=false)
    (witness : ∀ i,status i=true→∃ w,pos (i+1) w)
    (g : G) (hg : receipt g) :
    ∃ i, i<n ∧ status (i+1)=false ∧
      ∃ w, pos (i+1) w ∧ ∀ p, ¬short (i+1) p := by
  obtain ⟨i,hi,hy,hf⟩ := mixed_boundary status n h0 hn
  obtain ⟨w,hw⟩ := witness i hy
  exact ⟨i,hi,hf,w,hw,meta_receipt_blocks_row pos short receipt sound g hg (i+1) w hw⟩

#print axioms cofinal_or_exhaust
#print axioms terminal_no_reply
#print axioms terminal_hard
#print axioms terminal_cofinal
#print axioms mixed_boundary
#print axioms meta_receipt_blocks_row
#print axioms mixed_paid_witness_or_hard
end PrefixCertificate2667
