import PaperIIIMCVPDNF

namespace ATGPaperIIIMCVPDNFWires
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open PaperI.NativeFormula ATG.GuardedResourcePrograms ATGPaperIIIMCVPDNF

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem even_eq (z j : M.Num) (he : evenM M z=evenM M j) : z=j := by
  apply (rect_unique F HV s z j M.zero M.zero 2 (nv_strict F 0 2 (by decide))
    (nv_strict F 0 2 (by decide)) ?_).1
  rw [F.B3,F.B3]; exact he

theorem odd_eq (z j : M.Num) (he : oddM M z=oddM M j) : z=j :=
  even_eq F HV s z j (F.B2 _ _ he)

theorem even_ne_odd (z j : M.Num) : evenM M z≠oddM M j := by
  intro he
  have hh : M.add (M.mul z (nv M 2)) M.zero=M.add (M.mul j (nv M 2)) (nv M 1) := by
    rw [F.B3,nv_suc (M:=M) 0,F.B4]; change M.mul z (nv M 2)=suc M (M.add (M.mul j (nv M 2)) M.zero); rw [F.B3]
    exact he
  have eq := (rect_unique F HV s z j M.zero (nv M 1) 2
    (nv_strict F 0 2 (by decide)) (nv_strict F 1 2 (by decide)) hh).2
  exact (nv_strict F 0 1 (by decide)).2 eq

theorem odd_next (z : M.Num) : suc M (oddM M z)=evenM M (suc M z) := by
  unfold oddM evenM
  rw [suc_mul F HV s]
  change suc M (suc M (M.mul z (nv M 2)))=M.add (M.mul z (nv M 2)) (suc M (suc M M.zero))
  rw [F.B4,F.B4,F.B3]

theorem even_mono (z j : M.Num) (h : M.le z j) : M.le (evenM M z) (evenM M j) :=
  mul_mono F HV s _ _ _ h

theorem odd_mono (z j : M.Num) (h : M.le z j) : M.le (oddM M z) (oddM M j) :=
  suc_le_suc F _ _ (even_mono F HV s z j h)

theorem even_le_odd (z j : M.Num) (h : M.le z j) : M.le (evenM M z) (oddM M j) :=
  le_suc F _ _ (even_mono F HV s z j h)

theorem gate_word (n : NEnv M) :
    ∃ G : M.Str,∀ z,M.le z (n 1)→∀ x,strict M x (n 0)→
      M.bit (pairM M (oddM M z) x) G ∧ ¬M.bit (pairM M (evenM M (suc M z)) x) G := by
  let bound := suc M (pairM M (evenM M (suc M (n 1))) (n 0))
  obtain ⟨G,hL,H⟩ := comprehension_of_satisfies M HV gateMatrix n s bound
  refine ⟨G,?_⟩
  intro z hz x hx
  have Hodd : M.le (oddM M z) (evenM M (suc M (n 1))) := by
    rw [← odd_next F HV s]
    exact le_suc F _ _ (odd_mono F HV s z (n 1) hz)
  have Heven := even_mono F HV s _ _ (suc_le_suc F _ _ hz)
  have ho := (F.B11 _ _).mp (pairM_mono F HV s _ _ _ _ Hodd hx.1)
  have he := (F.B11 _ _).mp (pairM_mono F HV s _ _ _ _ Heven hx.1)
  refine ⟨(H _ ho).mpr ((gate_sem M n s _).mpr ⟨z,hz,x,hx,rfl⟩),?_⟩
  intro h
  obtain ⟨z',_,x',_,he'⟩ := (gate_sem M n s _).mp ((H _ he).mp h)
  exact even_ne_odd F HV s _ _ (pairM_injective F HV s _ _ _ _ he').1

theorem edge_word (A O : Formula) (n : NEnv M) :
    ∃ E : M.Str,∀ z,M.le z (n 1)→∀ u,strict M u (n 0)→∀ x,strict M x (n 0)→
      (M.bit (pairM M (pairM M (evenM M z) u) x) E ↔ Edge M A n s z u x) ∧
      (M.bit (pairM M (pairM M (oddM M z) u) x) E ↔ Edge M O n s z u x) := by
  let bound := suc M (pairM M (pairM M (oddM M (n 1)) (n 0)) (n 0))
  obtain ⟨E,hL,H⟩ := comprehension_of_satisfies M HV (edgeMatrix A O) n s bound
  refine ⟨E,?_⟩
  intro z hz u hu x hx
  have hh (t : M.Num) (ht : M.le t (oddM M (n 1))) :
      strict M (pairM M (pairM M t u) x) bound :=
    (F.B11 _ _).mp (pairM_mono F HV s _ _ _ _ (pairM_mono F HV s _ _ _ _ ht hu.1) hx.1)
  rw [H _ (hh _ (even_le_odd F HV s z (n 1) hz)),
      H _ (hh _ (odd_mono F HV s z (n 1) hz)),edge_sem,edge_sem]
  have unpack (v w u' x' : M.Num) (he : pairM M (pairM M v u) x=pairM M (pairM M w u') x') :
      v=w ∧ u=u' ∧ x=x' := by
    obtain ⟨e1,e2⟩ := pairM_injective F HV s _ _ _ _ he
    obtain ⟨e3,e4⟩ := pairM_injective F HV s _ _ _ _ e1
    exact ⟨e3,e4,e2⟩
  constructor
  · constructor
    · rintro ⟨j,_,v,_,w,_,h⟩
      rcases h with ⟨he,ha⟩|⟨he,ho⟩
      · obtain ⟨he',e2,e3⟩ := unpack _ _ v w he
        have heJ := even_eq F HV s z j he'
        subst j v w; exact ha
      · exact False.elim (even_ne_odd F HV s _ _ (unpack _ _ v w he).1)
    · intro h
      exact ⟨z,hz,u,hu,x,hx,Or.inl ⟨rfl,h⟩⟩
  · constructor
    · rintro ⟨j,_,v,_,w,_,h⟩
      rcases h with ⟨he,ha⟩|⟨he,ho⟩
      · exact False.elim (even_ne_odd F HV s _ _ (unpack _ _ v w he).1.symm)
      · obtain ⟨he',e2,e3⟩ := unpack _ _ v w he
        have heJ := odd_eq F HV s z j he'
        subst j v w; exact ho
    · intro h
      exact ⟨z,hz,u,hu,x,hx,Or.inr ⟨rfl,h⟩⟩

end ATGPaperIIIMCVPDNFWires
#print axioms ATGPaperIIIMCVPDNFWires.even_eq
#print axioms ATGPaperIIIMCVPDNFWires.odd_eq
#print axioms ATGPaperIIIMCVPDNFWires.even_ne_odd
#print axioms ATGPaperIIIMCVPDNFWires.odd_next
#print axioms ATGPaperIIIMCVPDNFWires.even_mono
#print axioms ATGPaperIIIMCVPDNFWires.odd_mono
#print axioms ATGPaperIIIMCVPDNFWires.even_le_odd
#print axioms ATGPaperIIIMCVPDNFWires.gate_word
#print axioms ATGPaperIIIMCVPDNFWires.edge_word
