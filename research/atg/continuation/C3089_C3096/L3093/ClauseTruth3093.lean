import RawPartition3093
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem literalNameUnique3093(Q:A.α→A.α→Prop)(i a p a' p':A.α)
    (hu:∀k c d,Q k c→Q k d→c=d)
    (h:RawLiteralI M Q i a p)(h':RawLiteralI M Q i a' p'):a=a'∧p=p':=by
  have hname:a=a':=by
    by_contra hne
    have hbad(u pu w pw:A.α)(hu0:RawLiteralI M Q i u pu)(hw:RawLiteralI M Q i w pw)(hl:ltP A u w):False:=by
      have he:ltP A (literalEnd3093 A i u) (literalEnd3093 A i w):=by
        unfold literalEnd3093
        apply add_lt_mono_left A C
        obtain ⟨d,hd⟩:=hl
        exact ⟨d,by rw [succ_add A C,succ_add A C,hd]⟩
      have hlo:ltP A i (literalEnd3093 A i u):=⟨A.succ u,rfl⟩
      have h0:=rawLiteralEnd3093 A P Q i u pu hu0
      have h1:=literalInterior3093 A P Q i w pw (literalEnd3093 A i u) hw hlo he
      have heq:=hu _ _ _ h0 h1
      rw [numNV3085 A P,numNV3085 A P] at heq
      have :5=4:=numInj2981 A P heq
      omega
    rcases trichotomy A C a a' with hl|he|hl
    · exact hbad a p a' p' h h' hl
    · exact hne he
    · exact hbad a' p' a p h' h hl
  refine ⟨hname,?_⟩
  rcases h.1 with ⟨hp,hp'⟩|⟨hp,hp'⟩ <;> rcases h'.1 with ⟨hq,hq'⟩|⟨hq,hq'⟩
  · exact hp.trans hq.symm
  · have he:=hu _ _ _ hp' hq'
    rw [numNV3085 A P,numNV3085 A P] at he
    have :3=2:=numInj2981 A P he
    omega
  · have he:=hu _ _ _ hp' hq'
    rw [numNV3085 A P,numNV3085 A P] at he
    have :2=3:=numInj2981 A P he
    omega
  · exact hp.trans hq.symm

-- Exact semantic clause prefix value. This is the old raw literal
-- truth predicate (same as RawHitI), with earlier-start restriction.
def ClausePrefixHit3093(Q:A.α→A.α→Prop)(x k:A.α):Prop:=
  ∃ i a p,ltP A i k∧RawLiteralI M Q i a p∧((M).bit a x↔p=(M).one)

-- Because actual raw literal intervals cannot overlap, moving past
-- one literal changes the prefix-OR by precisely that literal truth.
include P in
theorem clausePrefixUpdate3093(Q:A.α→A.α→Prop)(x i a p:A.α)
    (hu:∀k c d,Q k c→Q k d→c=d)(hl:RawLiteralI M Q i a p):
    ClausePrefixHit3093 A P Q x (A.succ (literalEnd3093 A i a))↔
      ClausePrefixHit3093 A P Q x i∨((M).bit a x↔p=(M).one):=by
  constructor
  · rintro ⟨j,n,q,hj,hjlit,hjval⟩
    rcases trichotomy A C j i with hlt|he|hgt
    · exact Or.inl ⟨j,n,q,hlt,hjlit,hjval⟩
    · subst j
      obtain ⟨rfl,rfl⟩:=literalNameUnique3093 A P Q i a p n q hu hl hjlit
      exact Or.inr hjval
    · have hdis:=literalDisjoint3093 A P Q i a p j n q hu hl hjlit hgt
      have hle:leP A j (literalEnd3093 A i a):=(lt_succ_le A C _ _).mp hj
      exact False.elim (lt_not_le A C _ _ hdis hle)
  · have he:ltP A i (A.succ (literalEnd3093 A i a)):=by
      have hi:leP A i (literalEnd3093 A i a):=add_ge_left A _ _
      exact (lt_succ_le A C _ _).mpr hi
    rintro (⟨j,n,q,hj,hjlit,hjval⟩|hv)
    · exact ⟨j,n,q,lt_trans A C _ _ _ hj he,hjlit,hjval⟩
    · exact ⟨i,a,p,he,hl,hv⟩

#print axioms literalNameUnique3093
#print axioms clausePrefixUpdate3093
end ATG.PAResearch.L2781
