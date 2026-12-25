import PNP.TM.IndexedCell
import PNP.TM.BinaryCounter

/-! Read a bit at a unary on-tape index, test its polarity, and restore the
entire tape. The supplied index controls navigation; it is not compiled
into finite control. Range validation and index construction are separate. -/
namespace PNP.TM.IndexedBitRead

def finish (polarity : Bool) : TM 1 where
  start := 0
  transition := fun _ s =>
    ⟨.halted (if s = bitToSymbol polarity then .accept else .reject), .mark, .stay⟩

def machine (polarity : Bool) : TM 173 := seq (IndexedCell.machine id) (finish polarity)

def time (index : Nat) : Nat := 10 * index * index + 22 * index + 14

theorem run (polarity : Bool) (pre : List Symbol) (bit : Bool) (older tail : List Symbol) :
    ∃ t, t ≤ time pre.length ∧
      steps (machine polarity) ⟨.running (machine polarity).start,
        CountedAccess.layout pre.length 0 older (pre ++ bitToSymbol bit :: tail)⟩ t =
        ⟨.halted (if bit = polarity then .accept else .reject),
          CountedAccess.layout pre.length 0 older (pre ++ bitToSymbol bit :: tail)⟩ := by
  obtain ⟨i, hi, hr⟩ := IndexedCell.run id pre (bitToSymbol bit) older tail
  have hf : steps (finish polarity) ⟨.running (finish polarity).start,
      IndexedCell.outputTape pre.length (bitToSymbol bit) older (pre ++ bitToSymbol bit :: tail)⟩ 1 =
      ⟨.halted (if bit = polarity then .accept else .reject),
        CountedAccess.layout pre.length 0 older (pre ++ bitToSymbol bit :: tail)⟩ := by
    cases bit <;> cases polarity <;> rfl
  obtain ⟨t, ht, he⟩ := seq_bounded_runs (IndexedCell.machine id) (finish polarity)
    _ _ _ i 1 _ hr hf
  refine ⟨t, ?_, he⟩
  rw [IndexedCell.time_eq] at hi
  unfold time
  omega

theorem read_bits (polarity : Bool) (a width index : Nat) (hi : index < width)
    (older tail : List Symbol) :
    ∃ t, t ≤ time index ∧
      steps (machine polarity) ⟨.running (machine polarity).start,
        CountedAccess.layout index 0 older ((BinaryCounter.bits a width).map bitToSymbol ++ tail)⟩ t =
        ⟨.halted (if (a / 2 ^ index % 2 == 1) = polarity then .accept else .reject),
          CountedAccess.layout index 0 older ((BinaryCounter.bits a width).map bitToSymbol ++ tail)⟩ := by
  let bs := BinaryCounter.bits a width
  have hidx : index < bs.length := by simpa [bs] using hi
  have hbit := (List.getElem?_eq_some_iff.mp (BinaryCounter.bits_getElem? a width index hi)).2
  have hsplit : bs = bs.take index ++ bs[index] :: bs.drop (index + 1) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have hlen : (bs.take index).length = index := by simp [List.length_take, Nat.min_eq_left (by omega : index ≤ bs.length)]
  obtain ⟨t, ht, hr⟩ := run polarity ((bs.take index).map bitToSymbol) bs[index]
    older ((bs.drop (index + 1)).map bitToSymbol ++ tail)
  simp only [List.length_map, hlen] at ht hr
  have hdata : (bs.take index).map bitToSymbol ++ bitToSymbol bs[index] ::
      ((bs.drop (index + 1)).map bitToSymbol ++ tail) = bs.map bitToSymbol ++ tail := by
    conv => rhs; rw [hsplit]
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  rw [hdata, hbit] at hr
  exact ⟨t, ht, hr⟩

end PNP.TM.IndexedBitRead
