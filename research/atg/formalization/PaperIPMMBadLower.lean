import PaperIPMMBadData

/-! Complete finite BIP encoding-decoding counting for the simultaneous
badness event. Every bad restriction has the genuine separated-run lower
encoding fiber, and every encoded completion supplies the exact actual
s-stage decoder. This instantiates the former explicit lower-fiber gap
in decoded_bad_probability; no PMM hardness claim is used. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {N k l J r s : Nat}
variable {R : Restriction N k l} {F : Family N k J}

def encodedWitness (B : BadData R F s r) (G : LocalEncodings R B.H (freeUnion B)) :
    DecoderWitness G.val.val (freeChoice G.val) (retainedCore B) F s r where
  selected:=B.C
  tag:=B.tag
  member:=B.member
  present:=selected_present_encoded B G
  retained:=by
    intro e he
    obtain ⟨i,hi⟩:=(termUnion_mem _ _).mp (Finset.mem_inter.mp he).2
    exact selected_present_encoded B G i e hi
  width:=B.width
  nontrivial:=by
    intro i t ht h
    apply B.nontrivial i t ht
    intro e he
    have h' :=h e he
    rw [←fixed_complete_equal B.H G.val] at h'
    rcases Finset.mem_union.mp h' with hfixed|hcore
    · exact Finset.mem_union_left _ hfixed
    · exact Finset.mem_union_right _ (Finset.mem_inter.mp hcore).1
  separated:=by
    intro i j e f he hf hne hnf hfree hlabel
    have heG:=selected_present_encoded B G i e he
    have hfG:=selected_present_encoded B G j f hf
    have hfe : e.src∈R.live e.layer.castSucc := (freeChoice_source G.val e heG).mp hfree
    have hff : f.src∈R.live f.layer.castSucc := (freeChoice_source G.val f hfG).mp (hlabel ▸ hfree)
    let E : FreeEdge R:=⟨e,hfe,present_free_dst G.val e heG hfe⟩
    let Q : FreeEdge R:=⟨f,hff,present_free_dst G.val f hfG hff⟩
    have hEU:E∈freeUnion B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(termUnion_mem _ _).mpr ⟨i,he⟩⟩
    have hQU:Q∈freeUnion B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,(termUnion_mem _ _).mpr ⟨j,hf⟩⟩
    have hr : SameRun B.H.val (originalU R (freeUnion B)) e f := G.property.2 E Q hEU hQU hlabel
    have heH : Unknown (G:=B.H.val) (freeChoice B.H) (retainedCore B) e :=
      ⟨hne,(freeChoice_source B.H e (B.present i e he)).mpr hfe⟩
    have hfH : Unknown (G:=B.H.val) (freeChoice B.H) (retainedCore B) f :=
      ⟨hnf,(freeChoice_source B.H f (B.present j f hf)).mpr hff⟩
    exact sameRun_unknown_owner B.H.val (freeChoice B.H) (retainedCore B) (originalU R (freeUnion B))
      B.C (core_independent B) (original_freeUnion_term B) i j e f he hf heH hfH hr

theorem actual_encodes_of_local (B : BadData R F s r) (G : LocalEncodings R B.H (freeUnion B)) :
    Encodes F s r G.val.val R :=
  ⟨G.val.property,retainedCore B,core_count B,⟨encodedWitness B G⟩⟩

def Bad (F : Family N k J) (s r : Nat) (R : Restriction N k l) : Prop := Nonempty (BadData R F s r)

theorem bad_encodingFiber_lower (F : Family N k J) (R : BadR (Bad (l:=l) F s r)) (hl:0<l)
    (hroom:2*(r*s)*(r*s)≤l) : l.factorial^k≤2*l^(r*s)*Fintype.card (EncOverR (Bad (l:=l) F s r) (Encodes F s r) R) := by
  let B : BadData R.val F s r:=Classical.choice R.property
  let f : LocalEncodings R.val B.H (freeUnion B)→EncOverR (Bad F s r) (Encodes F s r) R :=
    fun G=>⟨G.val.val,actual_encodes_of_local B G⟩
  have hf : Function.Injective f := by
    intro G H he
    apply Subtype.ext;apply Subtype.ext
    exact congrArg (fun x : EncOverR (Bad F s r) (Encodes F s r) R=>x.val) he
  have hp:=freeUnion_count B
  have hroom' : 2*(freeUnion B).card*(freeUnion B).card≤l := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp) hp).trans hroom
  have h:=actual_local_lower_fraction R.val B.H (freeUnion B) (freeUnion_present B) hl hroom'
  have hc := Fintype.card_le_of_injective f hf
  have hs := Nat.pow_le_pow_right hl hp
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hc)

/-- Actual cross-multiplied simultaneous switching bad-event probability,
now with no unproved encoding-fiber hypothesis. The extra coarse advice
factor (s*k+1)^(rs) is polynomial in k for fixed r,s, adequate for the
explicit depth induction. `Bad` is deliberately at least as inclusive
as unresolved-child witnesses: merely no already-contained term is
required, not a semantic assumption that the child is unforced. -/
theorem simultaneous_bad_bound (F : Family N k J) (hl:0<l) (hroom:2*(r*s)*(r*s)≤l) :
    Fintype.card (BadR (Bad F s r : Restriction N k l→Prop))*N.choose l≤
      Fintype.card (Restriction N k l)*(2*l^(r*s))*decoderBound N k l J r s :=
  decoded_bad_probability F (Bad F s r) (fun R=>bad_encodingFiber_lower F R hl hroom)

#print axioms actual_encodes_of_local
#print axioms bad_encodingFiber_lower
#print axioms simultaneous_bad_bound
end
end PaperI.PMM
