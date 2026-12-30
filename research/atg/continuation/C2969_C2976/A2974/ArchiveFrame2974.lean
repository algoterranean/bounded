import Codec2974
import PaperIIConePack
namespace A2974
open ATG.PaperII (Word)
/-- The standalone physical encoder is bit-for-bit the historical
marked pair and recursive list encoding, not a new abstract codec. -/
theorem frame_encode_exact (ws:List Word):PaidCodec.encode ws=ATG.PaperII.ConePack.encode ws:=by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>simp only [PaidCodec.encode,ATG.PaperII.ConePack.encode,ih];rfl

theorem frame_decode_exact (w:Word):PaidCodec.decode w=ATG.PaperII.ConePack.decode w:=by
  cases h:PaidCodec.decode w with
  | some ws=>
    have he:=PaidCodec.decode_sound w ws h
    rw [frame_encode_exact] at he
    rw [←he,ATG.PaperII.ConePack.decode_complete]
  | none=>
    cases h':ATG.PaperII.ConePack.decode w with
    | none=>rfl
    | some ws=>
      have he:=ATG.PaperII.ConePack.decode_sound w ws h'
      rw [←frame_encode_exact] at he
      rw [←he,PaidCodec.decode_complete] at h
      contradiction
#print axioms frame_encode_exact
#print axioms frame_decode_exact
end A2974
