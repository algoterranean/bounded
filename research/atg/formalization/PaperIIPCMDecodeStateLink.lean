import PaperI
namespace ATG.PaperII.PCMDecodeStateLink
open PaperI.Native

theorem decodeWire_state {k:Kind} {q n T:Nat} {w:WireRow} {c:Config}
    (h:decodeWire k q n T w=some c) :
    decodeHot (q+2) w.state=some c.state :=by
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
          cases k with
          | search=>
            cases hl:decodeHot (T+1) w.outLength with
            | none=>simp [hs,hh,hw,hc,hl,Bind.bind,Option.bind] at h
            | some l=>
              simp [hs,hh,hw,hc,hl,Bind.bind,Option.bind] at h
              obtain ⟨_,_,he⟩:=h
              rw [←he]
          | decision=>
            simp [hs,hh,hw,hc,Bind.bind,Option.bind] at h
            obtain ⟨_,_,he⟩:=h
            rw [←he]

theorem decodeList_get {α β:Type} (f:α→Option β) (xs:List α) (ys:List β)
    (h:decodeList f xs=some ys) :
    ys.length=xs.length ∧
    ∀ i<xs.length,∀ a b,f (xs.getD i a)=some (ys.getD i b) :=by
  induction xs generalizing ys with
  | nil=>
    simp [decodeList] at h
    subst ys
    simp
  | cons x xs ih=>
    cases hx:f x with
    | none=>simp [decodeList,hx,Bind.bind,Option.bind] at h
    | some y=>
      cases ht:decodeList f xs with
      | none=>simp [decodeList,hx,ht,Bind.bind,Option.bind] at h
      | some zs=>
        simp [decodeList,hx,ht,Bind.bind,Option.bind] at h
        subst ys
        obtain ⟨hlen,hs⟩:=ih zs ht
        refine ⟨by simp [hlen],?_⟩
        intro i hi a b
        cases i with
        | zero=>simpa using hx
        | succ i=>simpa using hs i (by simp at hi;omega) a b

#print axioms decodeWire_state
#print axioms decodeList_get
end ATG.PaperII.PCMDecodeStateLink
