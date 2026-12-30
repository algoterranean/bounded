import Signed3006
import Packing3006
import OldField2998
import PaperIISourceOrdinaryVerifier1069
namespace A3006
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.SourceMarkerClosure ATG.GrammarVPVSorted
open ATG.PaperII.SourceOrdinaryVerifier1069 ATG.PaperII.PCMRecordFields
open A2966 A2990 A2998
open PaperI.Native
noncomputable section
set_option maxHeartbeats 1200000

/-- Native global D with actual physical single-word replies, in the
historical source hull only. The solver and one common degree are chosen
before any query; certificate word z is represented. Both query strands
are canonical strings, as in the old syntax. -/
def PackedTotal (U:Large Bits)(g:Nat→Routine):Prop:=
  ∃ E:Bits→Car .str,∃ d:Bits→Nat,
    TypedRep U g .str E∧TypedRep U g .num d∧
    U.mem (fun x=>valid (E x))∧U.mem (fun x=>0<d x)∧
    ∀ F c:Bits→Car .str,TypedRep U g .str F→U.mem (fun x=>marked (F x))→TypedRep U g .str c→
      ∃ z:Bits→Word,Represented U g z∧
        U.mem (fun x=>nativeQ (E x).val (F x).val (degreeWord (d x)) (c x).val (z x)=true)

theorem signed_to_packed (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (h:SignedTotal U g):PackedTotal U g:=by
  obtain ⟨E,d,hE,hd,hV,hpos,h⟩:=h
  refine ⟨E,d,hE,hd,hV,hpos,?_⟩
  intro F c hF hm hc
  obtain ⟨t,Z,W,a,b,ht,hZ,hW,ha,hv,hpol⟩:=h F c hF hm hc
  let r:=fun x=>NativeReply.mk (t x) (d x) b (Z x).val (W x).val (a x).val
  refine ⟨fun x=>replyWord (r x),reply_rep U g hg t d Z W a b ht hd hZ hW ha,?_⟩
  apply U.mono _ (U.inter hv hpol)
  intro x hx
  obtain ⟨hm,A,hA,hn⟩:=hx.1
  have he:=ControllerPreCompose1068.parsed_exact .decision _ _ hA
  have hf:(F x).val=mark (rawOf (F x)):=(congrArg Subtype.val (marked_raw _ hm)).symm
  have hv':(if b then RawParser.verify (F x).val (a x).val
      else !RawParser.verify (F x).val (c x).val)=true:=by
    cases b
    · have hn:=hx.2
      change ¬markedVerify (F x) (c x) at hn
      cases h:RawParser.verify (F x).val (c x).val
      · rfl
      · exact False.elim (hn ((std_marked_verify _ _).mp h))
    · exact (std_marked_verify _ _).mpr hx.2
  rw [he,hf]
  exact nativeQ_complete A (rawOf (F x)) (c x).val (r x) (by simpa [he] using hA)
    hn (by simpa [r,hf] using hv')

-- Project one raw accepted word to the literal old fields. Sign is
-- externally split by ultrafilter; no represented Boolean selector.
theorem query_fields (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (E F c:Bits→Car .str)(d:Bits→Nat)(z:Bits→Word)(hz:Represented U g z)
    (h:U.mem (fun x=>nativeQ (E x).val (F x).val (degreeWord (d x)) (c x).val (z x)=true)):
    ∃ t:Bits→Nat,∃ Z W a:Bits→Car .str,∃ b:Bool,
      TypedRep U g .num t∧TypedRep U g .str Z∧TypedRep U g .str W∧TypedRep U g .str a∧
      U.mem (fun x=>typedVerdict (E x) (d x) (F x) (t x) (Z x) (W x) b)∧
      U.mem (fun x=>if b then markedVerify (F x) (a x) else ¬markedVerify (F x) (c x)):=by
  let t:=timeField z
  let Z:=strField z 3
  let W:=strField z 4
  let a:=strField z 5
  let P:=fun b:Bool=>fun x=>nativeQ (E x).val (F x).val (degreeWord (d x)) (c x).val (z x)=true ∧
    ∃ r,parseReply (z x)=some r∧r.yes=b
  have hc:U.mem (fun x=>P false x∨P true x):=by
    apply U.mono _ h
    intro x hx
    obtain ⟨r,A,raw,hr,hu,hA,hF,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ hx
    cases hb:r.yes
    · exact Or.inl ⟨hx,r,hr,hb⟩
    · exact Or.inr ⟨hx,r,hr,hb⟩
  have ha (b:Bool)(hb:U.mem (P b)):
      U.mem (fun x=>typedVerdict (E x) (d x) (F x) (t x) (Z x) (W x) b ∧
        (if b then markedVerify (F x) (a x) else ¬markedVerify (F x) (c x))) :=by
    apply U.mono _ hb
    intro x hx
    obtain ⟨r,A,raw,hr,hu,hA,hF,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ hx.1
    obtain ⟨r',hr',hyes⟩:=hx.2
    rw [hr] at hr'
    cases hr'
    have he:=reply_parse_sound _ _ hr
    have hdeg:d x=r.degree:=by
      have hh:=congrArg List.length hu
      simp [degreeWord,unaryBits,mark] at hh
      omega
    have hraw:(F x).val=mark raw:=unmark_exact hF
    have hf:marked (F x):=by
      change (F x).val≠[]
      rw [hraw];simp [mark]
    have hraw':rawOf (F x)=raw:=by simp [rawOf,hraw,mark]
    have ht:t x=r.elapsed:=timeField_exact z x r hr
    have hZ:(Z x).val=r.trace:=by
      obtain ⟨v,hv⟩:=trace_marked hV.2.1
      apply strField_exact z x 3 _ v _ hv
      rw [←he];exact (nth_reply r).2.2.2.1
    have hW:(W x).val=r.clock:=by
      obtain ⟨v,hv⟩:=clock_marked hV.2.2.1
      apply strField_exact z x 4 _ v _ hv
      rw [←he];exact (nth_reply r).2.2.2.2.1
    refine ⟨⟨hf,A,hA,?_⟩,?_⟩
    · rw [hdeg,hraw',ht,hZ,hW,←hyes]
      exact hV
    · rw [hyes] at hpol
      cases b
      · intro hval
        have ht:RawParser.verify (F x).val (c x).val=true:=(std_marked_verify _ _).mpr hval
        simp [ht] at hpol
      · have hv:RawParser.verify (F x).val r.assignment=true:=hpol
        obtain ⟨v,hv',f,hf',hV'⟩:=(RawParser.verify_iff _ _).mp hv
        have hmark:unmark r.assignment=some v:=by rw [←hv'];exact unmark_mark _
        have hh:(a x).val=r.assignment:=by
          apply strField_exact z x 5 _ v _ hmark
          rw [←he];exact (nth_reply r).2.2.2.2.2
        apply (std_marked_verify _ _).mp
        rw [hh];exact hv
  have ht:=time_rep U g hg z hz
  have hZ:=str_rep U g hg z hz 3
  have hW:=str_rep U g hg z hz 4
  have hA:=str_rep U g hg z hz 5
  rcases U.split hc with hb|hb
  · exact ⟨t,Z,W,a,false,ht,hZ,hW,hA,U.mono (fun _ h=>h.1) (ha false hb),U.mono (fun _ h=>h.2) (ha false hb)⟩
  · exact ⟨t,Z,W,a,true,ht,hZ,hW,hA,U.mono (fun _ h=>h.1) (ha true hb),U.mono (fun _ h=>h.2) (ha true hb)⟩

theorem packed_to_signed (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (h:PackedTotal U g):SignedTotal U g:=by
  obtain ⟨E,d,hE,hd,hV,hpos,h⟩:=h
  refine ⟨E,d,hE,hd,hV,hpos,?_⟩
  intro F c hF hm hc
  obtain ⟨z,hz,hq⟩:=h F c hF hm hc
  exact query_fields U g hg E F c d z hz hq

theorem packed_signed_iff (U:Large Bits)(g:Nat→Routine)(hg:Covers g):
    PackedTotal U g↔SignedTotal U g:=
  ⟨packed_to_signed U g hg,signed_to_packed U g hg⟩

#print axioms signed_to_packed
#print axioms query_fields
#print axioms packed_to_signed
#print axioms packed_signed_iff
end
end A3006
