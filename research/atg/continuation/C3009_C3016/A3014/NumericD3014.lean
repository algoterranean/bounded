import Final3006
import PaperIISourceUnaryClosure
namespace A3014
open A2966 A2990 A2998 A3006
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.BinaryCarrier1071
open ATG.GrammarVPVSorted ATG.CanonicalStrings ATG.NonstandardStrings
open PaperI.Native
open ATG.BinaryPVCut
local notation "Bits" => PaperI.Native.Bits
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact native raw Q on canonical numerically encoded marked words.
On F=0 use the old unmarked-vacuity convention at quantifier level
rather than altering this characteristic function. -/
def numericQ (E u F c z:Nat):Bool:=nativeQ E.bits F.bits u.bits c.bits z.bits

def NumericD (U:Large Bits)(g:Nat→Routine):Prop:=
  ∃ E u:Bits→Nat,BRep U g E∧BRep U g u ∧
    ∀ F c:Bits→Nat,BRep U g F→U.mem (fun x=>(F x).bits≠[])→BRep U g c→
      ∃ z:Bits→Nat,BRep U g z∧
        U.mem (fun x=>numericQ (E x) (u x) (F x) (c x) (z x)=true)

theorem str_numeric_rep (U:Large Bits)(g:Nat→Routine)(s:Bits→Car .str)(hs:TypedRep U g .str s):
    BRep U g (fun x=>decodeBits ((s x).val)):=by
  unfold BRep
  apply typed_saturate U g hs
  apply U.mono _ U.whole
  intro x _
  apply Subtype.ext
  exact decode_canon_bits _ (s x).property

theorem str_numeric_exact (s:Car .str):(decodeBits s.val).bits=s.val:=
  decode_canon_bits _ s.property

theorem degree_rep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (d:Bits→Nat)(hd:TypedRep U g .num d):
    BRep U g (fun x=>decodeBits (degreeWord (d x))):=by
  exact str_numeric_rep U g (fun x=>markedStr (unaryBits (d x)))
    (marked_rep U g (marker_closed U g hg) _ hd)

theorem degree_numeric_exact (d:Nat):(decodeBits (degreeWord d)).bits=degreeWord d:=
  str_numeric_exact (markedStr (unaryBits d))

theorem reply_is_marked (z:Word)(r:NativeReply)(h:parseReply z=some r):
    ∃ w,unmark z=some w:=by
  have he:=reply_parse_sound z r h
  -- actual ConePack list encode equals one physical marked pair
  rw [←he]
  unfold replyWord ATG.PaperII.ConePack.encode RawParser.pairEncode
  exact ⟨_,unmark_mark _⟩

theorem numeric_reply_exact (z:Word)(r:NativeReply)(h:parseReply z=some r):
    (decodeBits (mark z.dropLast)).bits=z:=by
  obtain ⟨w,hw⟩:=reply_is_marked z r h
  rw [unmark_exact hw]
  simpa [mark] using str_numeric_exact (markedStr w)

theorem packed_to_numeric (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (h:PackedTotal U g):NumericD U g:=by
  obtain ⟨E,d,hE,hd,hV,hpos,h⟩:=h
  refine ⟨fun x=>decodeBits (E x).val,fun x=>decodeBits (degreeWord (d x)),
    str_numeric_rep U g _ hE,degree_rep U g hg d hd,?_⟩
  intro F c hF hm hc
  let f:=fun x=>canonBits (F x)
  let C:=fun x=>canonBits (c x)
  obtain ⟨z,hz,hq⟩:=h f C hF hm hc
  let z':=fun x=>markedStr ((z x).dropLast)
  have hrep:TypedRep U g .str z':=marked_rep U g (marker_closed U g hg) _ ((marker_closed U g hg).stripRep _ hz)
  refine ⟨fun x=>decodeBits (z' x).val,str_numeric_rep U g z' hrep,?_⟩
  apply U.mono _ hq
  intro x hx
  obtain ⟨r,A,raw,hr,hu,hA,hF,hv,hpol⟩:=nativeQ_sound _ _ _ _ _ hx
  unfold numericQ
  rw [str_numeric_exact,degree_numeric_exact]
  change nativeQ (E x).val (F x).bits (degreeWord (d x)) (c x).bits
    (decodeBits (mark ((z x).dropLast))).bits=true
  rw [numeric_reply_exact _ _ hr]
  exact hx

theorem numeric_to_packed (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (h:NumericD U g):PackedTotal U g:=by
  obtain ⟨E,u,hE,hu,h⟩:=h
  let d:=fun x=>(u x).bits.length-1
  let e:=fun x=>canonBits (E x)
  have hd:TypedRep U g .num d:=SourceUnaryClosure.pd_rep U g hg _
      (SourceUnaryClosure.length_rep U g hg _ hu)
  have hf:BRep U g (fun _=>1):=by
    change Represented U g (fun _=>(1:Nat).bits)
    rw [Nat.one_bits]
    exact ATG.PaperII.SourceFiniteEnv.const_rep U g hg [true]
  obtain ⟨z,hz,hq⟩:=h (fun _=>1) (fun _=>1) hf (U.mono (fun _ _=>by change (1:Nat).bits≠[];rw [Nat.one_bits];decide) U.whole) hf
  have hcode:U.mem (fun x=>valid (e x)∧0<d x):=by
    apply U.mono _ hq
    intro x hx
    obtain ⟨r,A,raw,hr,hdu,hA,hF,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ hx
    have hlen:=congrArg List.length hdu
    have hdeg: d x=r.degree:=by dsimp [d];simp [degreeWord,unaryBits,mark] at hlen;omega
    refine ⟨⟨A,hA⟩,?_⟩
    rw [hdeg]
    exact hV.1.choose_spec.1
  refine ⟨e,d,hE,hd,U.mono (fun _ h=>h.1) hcode,U.mono (fun _ h=>h.2) hcode,?_⟩
  intro F c hrF hm hrC
  obtain ⟨v,hv,hq⟩:=h (fun x=>decodeBits (F x).val) (fun x=>decodeBits (c x).val)
    (str_numeric_rep U g _ hrF) (U.mono (fun x hx=>by simpa [str_numeric_exact] using hx) hm)
    (str_numeric_rep U g _ hrC)
  refine ⟨fun x=>(v x).bits,hv,?_⟩
  apply U.mono _ hq
  intro x hx
  unfold numericQ at hx
  rw [str_numeric_exact,str_numeric_exact] at hx
  obtain ⟨r,A,raw,hr,hdu,hA,hF,hV,hpol⟩:=nativeQ_sound _ _ _ _ _ hx
  have hlen:=congrArg List.length hdu
  have hdeg:d x=r.degree:=by dsimp [d];simp [degreeWord,unaryBits,mark] at hlen;omega
  change nativeQ (E x).bits (F x).val (degreeWord (d x)) (c x).val (v x).bits=true
  rw [hdeg,←hdu]
  exact hx

theorem packed_numeric_iff (U:Large Bits)(g:Nat→Routine)(hg:Covers g):
    PackedTotal U g↔NumericD U g:=⟨packed_to_numeric U g hg,numeric_to_packed U g hg⟩

#print axioms str_numeric_rep
#print axioms degree_rep
#print axioms reply_is_marked
#print axioms numeric_reply_exact
#print axioms packed_to_numeric
#print axioms numeric_to_packed
#print axioms packed_numeric_iff
end
end A3014
