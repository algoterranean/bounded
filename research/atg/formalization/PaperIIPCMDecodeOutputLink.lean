import PaperI
namespace ATG.PaperII.PCMDecodeOutputLink
open PaperI.Native

/-- Original supplied decodeWire returns precisely the unpadded
actual output payload, with the declared width and canonical padding. -/
theorem decodeWire_output {q n T:Nat} {w:WireRow} {c:Config}
    (h:decodeWire .search q n T w=some c):
    ∃ l,decodeHot (T+1) w.outLength=some l ∧ w.outBits.length=T+1 ∧
      w.outBits=w.outBits.take l++List.replicate (T+1-l) false ∧
      c.output=w.outBits.take l :=by
  unfold decodeWire at h
  cases hs:decodeHot (q+2) w.state with
  | none=>simp [hs,Bind.bind,Option.bind] at h
  | some s=>
    cases hh:decodeHot (n+2) w.inputHead with
    | none=>simp [hs,hh,Bind.bind,Option.bind] at h
    | some ih=>
      cases hw:decodeList (decodeHot (T+1)) w.workHeads with
      | none=>simp [hs,hh,hw,Bind.bind,Option.bind] at h
      | some wh=>
        cases hc:decodeList (decodeList decodeTrit) w.workCells with
        | none=>simp [hs,hh,hw,hc,Bind.bind,Option.bind] at h
        | some wc=>
          cases hl:decodeHot (T+1) w.outLength with
          | none=>simp [hs,hh,hw,hc,hl,Bind.bind,Option.bind] at h
          | some l=>
            simp [hs,hh,hw,hc,hl,Bind.bind,Option.bind] at h
            obtain ⟨_,⟨hlen,hpad⟩,he⟩:=h
            refine ⟨l,rfl,hlen,hpad,?_⟩
            rw [←he]

#print axioms decodeWire_output
end ATG.PaperII.PCMDecodeOutputLink
