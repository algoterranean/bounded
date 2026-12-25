import PaperIPMMDecoderIncidence

/-! Actual partial connected components in a jointly consistent edge-set
U. A reference full matching H is used only to name path positions.
The connected run relation is precisely same H path with all intervening
edges in U. It is an equivalence on U and is preserved in any full
completion G of U. Separation of these real runs in G then supplies the
NoMergedComponents premise used by the deterministic decoder. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {N k l s : Nat}

def SameRun (H : Graph N k) (U : Finset (Edge N k)) (e f : Edge N k) : Prop :=
  label H e=label H f ∧ ∀ j : Fin k,min e.layer.val f.layer.val≤j.val→j.val≤max e.layer.val f.layer.val→edgeAt H (label H e) j∈U

theorem sameRun_refl (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) (e : Edge N k) (he:e∈U) : SameRun H U e e := by
  refine ⟨rfl,fun j h1 h2=>?_⟩
  have hj:j=e.layer:=Fin.ext (by simp at h1 h2;omega)
  rw [hj,edgeAt_recover H e (hU he)]
  exact he

theorem sameRun_symm (H : Graph N k) (U : Finset (Edge N k)) (e f : Edge N k) : SameRun H U e f→SameRun H U f e := by
  rintro ⟨h,hr⟩;refine ⟨h.symm,fun j hj1 hj2=>?_⟩
  rw [←h]
  exact hr j (by simpa [Nat.min_comm] using hj1) (by simpa [Nat.max_comm] using hj2)

theorem sameRun_trans (H : Graph N k) (U : Finset (Edge N k)) (e f g : Edge N k) :
    SameRun H U e f→SameRun H U f g→SameRun H U e g := by
  rintro ⟨h1,hR1⟩ ⟨h2,hR2⟩
  refine ⟨h1.trans h2,fun j hj1 hj2=>?_⟩
  by_cases h : min e.layer.val f.layer.val≤j.val ∧ j.val≤max e.layer.val f.layer.val
  · exact hR1 _ h.1 h.2
  · rw [h1]
    apply hR2 <;> omega

def RunSetoid (H : Graph N k) (U : Finset (Edge N k)) (hU:U⊆edges H) : Setoid U where
  r e f:=SameRun H U e.val f.val
  iseqv:=⟨fun e=>sameRun_refl H U hU e.val e.property,fun h=>sameRun_symm H U _ _ h,fun h h'=>sameRun_trans H U _ _ _ h h'⟩

/-- Two actual adjacent edges sharing their middle vertex have one
initial path label in any genuine completion. -/
theorem adjacent_label (G : Graph N k) (e f : Edge N k) (he:e∈edges G) (hf:f∈edges G)
    (hj:f.layer.val=e.layer.val+1) (hv:e.dst=f.src) : label G e=label G f := by
  rw [mem_edges] at he hf
  unfold label
  apply (frame G f.layer.val).injective
  rw [Equiv.apply_symm_apply,hj,frame_step]
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  exact he.trans hv

theorem edgeAt_adjacent (H : Graph N k) (z : Fin N) (i j : Fin k) (h:j.val=i.val+1) :
    (edgeAt H z i).dst=(edgeAt H z j).src := by
  change H i (frame H i.val z)=frame H j.val z
  rw [h,frame_step];rfl

/-- A contiguous actual U segment transfers to a single G path label if
both H and G contain U. This is not an assumption about arbitrary
unconnected edges of a term. -/
theorem transfer_segment (H G : Graph N k) (U : Finset (Edge N k)) (hG:U⊆edges G) (z : Fin N)
    (a b : Fin k) (hab:a.val≤b.val)
    (hseg:∀ j : Fin k,a.val≤j.val→j.val≤b.val→edgeAt H z j∈U) :
    label G (edgeAt H z a)=label G (edgeAt H z b) := by
  have aux : ∀ n : Nat,∀ j : Fin k,j.val=a.val+n→j.val≤b.val→label G (edgeAt H z a)=label G (edgeAt H z j) := by
    intro n
    induction n with
    | zero=>
      intro j hj _
      have : j=a:=Fin.ext (by omega)
      rw [this]
    | succ n ih=>
      intro j hj hjb
      let i:Fin k:=⟨a.val+n,by omega⟩
      have hi : i.val=a.val+n:=rfl
      have hprev:=ih i hi (by omega)
      exact hprev.trans (adjacent_label G _ _ (hG (hseg i (by omega) (by omega)))
        (hG (hseg j (by omega) hjb)) (by change j.val=i.val+1;omega) (edgeAt_adjacent H z i j (by omega)))
  exact aux (b.val-a.val) b (by omega) le_rfl

theorem sameRun_preserved (H G : Graph N k) (U : Finset (Edge N k)) (hH:U⊆edges H) (hG:U⊆edges G)
    (e f : Edge N k) (he:e∈U) (hf:f∈U) (h:SameRun H U e f) : label G e=label G f := by
  by_cases ho:e.layer.val≤f.layer.val
  · have hs := transfer_segment H G U hG (label H e) e.layer f.layer ho
      (fun j hj1 hj2=>h.2 j (by omega) (by omega))
    rw [edgeAt_recover H e (hH he),h.1,edgeAt_recover H f (hH hf)] at hs
    exact hs
  · have hr:=sameRun_symm H U e f h
    have hs := transfer_segment H G U hG (label H f) f.layer e.layer (by omega)
      (fun j hj1 hj2=>hr.2 j (by omega) (by omega))
    rw [edgeAt_recover H f (hH hf),hr.1,edgeAt_recover H e (hH he)] at hs
    exact hs.symm

/-- Full encoding G separates distinct reference U runs. The decoder
separation event follows with no assumption that distinct terms as a
whole lie on distinct paths. Only the actual connected components do. -/
theorem noMerged_of_run_separation (H G : Graph N k) (S : Choice N l) (C : Fin s→Term N k)
    (U : Finset (Edge N k)) (hH:U⊆edges H) (hG:U⊆edges G)
    (hmem : ∀ e,e∈U↔(∃ i,e∈C i) ∧ label G e∈S.val)
    (hsep : ∀ e f,e∈U→f∈U→label G e=label G f→SameRun H U e f) :
    NoMergedComponents G S C := by
  intro i j e f he hf hfree hl a ha haf
  have heU: e∈U := (hmem e).mpr ⟨⟨i,he⟩,hfree⟩
  have hfU: f∈U := (hmem f).mpr ⟨⟨j,hf⟩,hl ▸ hfree⟩
  have hr:=hsep e f heU hfU hl
  let x:=edgeAt H (label H e) a
  have hx:x∈U := hr.2 a (by omega) (by omega)
  have hr' : SameRun H U e x := by
    refine ⟨(edgeAt_label H (label H e) a).symm,?_⟩
    intro b hb1 hb2
    have hxl : x.layer=a:=rfl
    rw [hxl] at hb1 hb2
    exact hr.2 b (by omega) (by omega)
  have hxe:=sameRun_preserved H G U hH hG e x heU hx hr'
  have hx' : edgeAt G (label G e) a=x := by rw [hxe];exact edgeAt_recover G x (hG hx)
  rw [hx']
  exact ((hmem x).mp hx).1

#print axioms sameRun_refl
#print axioms sameRun_symm
#print axioms sameRun_trans
#print axioms adjacent_label
#print axioms edgeAt_adjacent
#print axioms transfer_segment
#print axioms sameRun_preserved
#print axioms noMerged_of_run_separation
end
end PaperI.PMM
