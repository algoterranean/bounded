import PaperIIIHaltingPRRec

set_option maxHeartbeats 4000000
namespace ATG.PaperIIIHalting
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATGPaperIIIV0Arith ATGPaperIIIV0Mod ATGPaperIIIModEntail
noncomputable section

theorem nv_std (a:Nat) : nv stdCanonical a=a := by
  induction a with
  | zero=>rfl
  | succ a ih=>change (show Nat from nv stdCanonical a)+1=a+1;rw [ih]

theorem rec_true {f g:Nat→Nat} {P Q:FullFormula} (hf:Represents f P) (hg:Represents g Q)
    (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M) (x:Nat)
    (hx:n 0=nv M x) (hy:n 1=nv M (recValue f g x.unpair.1 x.unpair.2)) :
    Holds M n s (RecFormula P Q) := by
  let z:=x.unpair.1
  let t:=x.unpair.2
  let F:=basic_facts M HV s
  obtain ⟨B,X,hB,hbit⟩:=table_bit M HV n s f g z t
  apply (rec_sem M P Q n s).mpr
  refine ⟨nv M z,nv M t,nv M B,X,?_,?_,?_,?_,?_,?_⟩
  · rw [hx,← Nat.pair_unpair x]
    exact psem_true M HV s z t
  · rw [hy]
    exact nv_le F _ _ (hB t le_rfl)
  · rw [hy]
    exact (hbit t le_rfl _ (hB t le_rfl)).mpr rfl
  · intro i hi
    obtain ⟨I,hI,rfl⟩:=numeral_exhaust F i t hi
    exact ⟨nv M (recValue f g z I),nv_le F _ _ (hB I hI),
      (hbit I hI _ (hB I hI)).mpr rfl⟩
  · intro a ha
    obtain ⟨A,hA,rfl⟩:=numeral_exhaust F a B ha.1
    have he := (hbit 0 (Nat.zero_le _) A hA).mp ha.2
    rw [he]
    exact gsem_true hf M HV (push X s) z
  · intro i a b h
    obtain ⟨I,hI,rfl⟩:=numeral_strict_exhaust F i t h.1
    obtain ⟨A,hA,rfl⟩:=numeral_exhaust F a B h.2.1
    obtain ⟨C,hC,rfl⟩:=numeral_exhaust F b B h.2.2.1
    have heA: A=recValue f g z I := (hbit I hI.le A hA).mp h.2.2.2.1
    have heC: C=recValue f g z (I+1) := (hbit (I+1) (by omega) C hC).mp h.2.2.2.2
    refine ⟨nv M (Nat.pair I A),nv M (Nat.pair z (Nat.pair I A)),
      psem_true M HV s I A,psem_true M HV s z (Nat.pair I A),?_⟩
    rw [heC,heA]
    exact gsem_true hg M HV (push X s) (Nat.pair z (Nat.pair I (recValue f g z I)))

theorem rec_std {f g:Nat→Nat} {P Q:FullFormula} (hf:Represents f P) (hg:Represents g Q)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    Holds stdCanonical n s (RecFormula P Q) ↔ n 1=recValue f g (n 0).unpair.1 (n 0).unpair.2 := by
  constructor
  · intro H
    obtain ⟨z,t,B,X,hpair,hy,hfinal,hrows,hbase,hstep⟩:=(rec_sem stdCanonical P Q n s).mp H
    change Nat at z t B
    have hpair':n 0=Nat.pair z t:=(psem_std z t _).mp hpair
    have hAll:∀ (i:Nat),i≤t→∀ (a:Nat),a≤B→RowSem stdCanonical X i a B→a=recValue f g z i:=by
      intro i
      induction i with
      | zero =>
        intro hi a ha h
        exact (gsem_std hf _ _ _).mp (hbase a ⟨ha,h⟩)
      | succ i ih =>
        intro hi a ha h
        have hi':i<t:=by omega
        obtain ⟨b,hb,hbit⟩:=hrows i hi'.le
        have he:=ih hi'.le b hb hbit
        obtain ⟨c,d,hc,hd,hG⟩:=hstep i b a
          ⟨⟨hi'.le,Nat.ne_of_lt hi'⟩,hb,ha,hbit,h⟩
        have hc':c=Nat.pair i b:=(psem_std _ _ _).mp hc
        have hd':d=Nat.pair z c:=(psem_std _ _ _).mp hd
        have hG':a=g d:=(gsem_std hg _ _ _).mp hG
        rw [hG',hd',hc',he]
        rfl
    rw [hpair',Nat.unpair_pair]
    exact hAll t le_rfl (n 1) hy hfinal
  · intro h
    exact rec_true hf hg stdCanonical std_satisfies_V0 n s (n 0)
      (by rw [nv_std]) (by rw [nv_std];exact h)

theorem repr_rec {f g:Nat→Nat} {P Q:FullFormula} (hf:Represents f P) (hg:Represents g Q) :
    Represents (Nat.unpaired fun z n=>recValue f g z n) (RecFormula P Q) :=
  ⟨fun M HV n s a ha hb=>rec_true hf hg M HV n s a ha hb,rec_std hf hg⟩

/-- Every unary primitive recursive graph is represented by a genuine
old-language two-sorted formula, with standard finite truth in every
bare-V0 model and no spurious standard witnesses. -/
theorem primitive_recursive_representable {f:Nat→Nat} (h:Nat.Primrec f) :
    ∃ P:FullFormula,Represents f P := by
  induction h with
  | zero=>exact ⟨_,repr_zero⟩
  | succ=>exact ⟨_,repr_succ⟩
  | left=>exact ⟨_,repr_left⟩
  | right=>exact ⟨_,repr_right⟩
  | pair _ _ ihf ihg=>
    obtain ⟨P,hP⟩:=ihf;obtain ⟨Q,hQ⟩:=ihg;exact ⟨_,repr_pair hP hQ⟩
  | comp _ _ ihf ihg=>
    obtain ⟨P,hP⟩:=ihf;obtain ⟨Q,hQ⟩:=ihg;exact ⟨_,repr_comp hP hQ⟩
  | prec _ _ ihf ihg=>
    obtain ⟨P,hP⟩:=ihf;obtain ⟨Q,hQ⟩:=ihg;exact ⟨_,repr_rec hP hQ⟩

end
end ATG.PaperIIIHalting

#print axioms ATG.PaperIIIHalting.nv_std
#print axioms ATG.PaperIIIHalting.rec_true
#print axioms ATG.PaperIIIHalting.rec_std
#print axioms ATG.PaperIIIHalting.repr_rec
#print axioms ATG.PaperIIIHalting.primitive_recursive_representable
