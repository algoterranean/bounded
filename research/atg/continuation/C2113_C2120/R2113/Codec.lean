
theorem decode_complete (ws : List Word) : decode (encode ws) = some ws :=
  readFuel_complete ws _ (by have := encode_ge ws; omega)

-- Same actual getD/slot expression as archived ConePack.
def slot (z : Word) (i : Nat) : Option Word := ((decode z).getD [])[i]?

theorem slotPacked (ws : List Word) (i : Nat) :
    slot (encode ws) i=ws[i]? := by simp [slot,decode_complete]

def redactFields (keep : Nat → Bool) (ws : List Word) : List Word :=
  ws.zipIdx |>.map (fun p=>if keep p.2 then p.1 else [])

theorem keptSlot (keep : Nat → Bool) (ws : List Word) (i : Nat)
    (hi : keep i=true) : slot (encode ws) i=slot (encode (redactFields keep ws)) i := by
  rw [slotPacked,slotPacked]
  by_cases hb : i<ws.length
  · simp [redactFields,List.getElem?_map,List.getElem?_zipIdx,hb,hi]
  · simp [redactFields,List.getElem?_map,List.getElem?_zipIdx,hb]

theorem redactionLength (keep : Nat → Bool) (ws : List Word) :
    (redactFields keep ws).length=ws.length := by simp [redactFields]

#print axioms decode_complete
#print axioms slotPacked
#print axioms keptSlot
#print axioms redactionLength
end R2113Codec
