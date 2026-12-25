import PaperIHardTraceOmission
import PaperIHardNativeBehavior

/-! On the actual long hard run all work tapes stay blank, true origin
heads stay zero, output is empty. Exact physical simple-row encoding. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula PaperI.DynamicProof
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem listCodec_bits_replicate (b t : Nat) (xs : Bits) (hx:xs.length=b) :
    (listCodec (bitsCodec b) t).encode (List.replicate t xs)=List.flatten (List.replicate t xs) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [List.replicate_succ]
    change xs ++ (listCodec (bitsCodec b) t).encode (List.replicate t xs)=xs++(List.replicate t xs).flatten
    rw [ih]

theorem flatten_replicate_false (b t : Nat) :
    List.flatten (List.replicate t (List.replicate b false))=List.replicate (t*b) false := by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm (t*b) b,List.replicate_add]

theorem simple_cells (T : Nat) :
    (cellsCodec .search T).encode ((encodeWire .search 0 0 T (cfg T 0 0 [])).workCells)=
      List.replicate (4*(T+1)) false := by
  have hh : (listCodec (bitsCodec 2) (T+1)).encode ((List.replicate (T+1) 0).map (beBits 2))=
      List.replicate ((T+1)*2) false := by
    rw [List.map_replicate,listCodec_bits_replicate _ _ _ (beBits_length _ _)]
    change List.flatten (List.replicate (T+1) [false,false])=_
    exact flatten_replicate_false 2 (T+1)
  change (listCodec (bitsCodec 2) (T+1)).encode ((List.replicate (T+1) 0).map (beBits 2)) ++
    ((listCodec (bitsCodec 2) (T+1)).encode ((List.replicate (T+1) 0).map (beBits 2)) ++ [])=_
  rw [hh,List.append_nil,←List.replicate_add]
  congr 1
  omega

def simpleWire (q n T c h : Nat) : Bits :=
  oneHot (q+2) c ++ (oneHot (n+2) h ++ (oneHot (T+1) 0 ++
    (oneHot (T+1) 0 ++ (List.replicate (4*(T+1)) false ++
      (oneHot (T+1) 0 ++ List.replicate (T+1) false)))))

theorem cfg_wire_exact (q n T c h : Nat) :
    (wireCodec .search q n T).encode (encodeWire .search q n T (cfg T c h []))=simpleWire q n T c h := by
  rw [wireEncode_layout]
  change oneHot (q+2) c ++ (oneHot (n+2) h ++
    ((headsCodec .search T).encode ([oneHot (T+1) 0,oneHot (T+1) 0]) ++
      ((cellsCodec .search T).encode ((encodeWire .search 0 0 T (cfg T 0 0 [])).workCells) ++
        (oneHot (T+1) 0++List.replicate (T+1) false))))=_
  rw [simple_cells]
  simp [simpleWire,headsCodec,tapes,listCodec,consCodec,bitsCodec,nilCodec,List.append_assoc]

theorem simpleWire_length (q n T c h : Nat) :
    (simpleWire q n T c h).length=(wireCodec .search q n T).size := by
  simp [simpleWire,oneHot_length,wireCodec_size,tapes,outWidth]
  omega

theorem simpleWire_bit (q n T c h x : Nat) (hc:c≤q+1) (hh:h≤n+1)
    (hx:x<(wireCodec .search q n T).size) :
    (simpleWire q n T c h).getD x false=true ↔
      x=c ∨ x=q+2+h ∨ x=q+2+(n+2) ∨ x=q+2+(n+2)+(T+1) ∨ x=q+2+(n+2)+6*(T+1) := by
  unfold simpleWire
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append,oneHot_length,List.length_append,List.length_replicate]
  rcases Nat.lt_or_ge x (q+2) with h1|h1
  · simp only [if_pos h1,←List.getD_eq_getElem?_getD,oneHot_get h1,decide_eq_true_eq]
    omega
  · rw [if_neg (by omega : ¬x<q+2)]
    rcases Nat.lt_or_ge (x-(q+2)) (n+2) with h2|h2
    · simp only [if_pos h2,←List.getD_eq_getElem?_getD,oneHot_get h2,decide_eq_true_eq]
      omega
    · rw [if_neg (by omega : ¬x-(q+2)<n+2)]
      rcases Nat.lt_or_ge (x-(q+2)-(n+2)) (T+1) with h3|h3
      · simp only [if_pos h3,←List.getD_eq_getElem?_getD,oneHot_get h3,decide_eq_true_eq]
        omega
      · rw [if_neg (by omega : ¬x-(q+2)-(n+2)<T+1)]
        rcases Nat.lt_or_ge (x-(q+2)-(n+2)-(T+1)) (T+1) with h4|h4
        · simp only [if_pos h4,←List.getD_eq_getElem?_getD,oneHot_get h4,decide_eq_true_eq]
          omega
        · rw [if_neg (by omega : ¬x-(q+2)-(n+2)-(T+1)<T+1)]
          rcases Nat.lt_or_ge (x-(q+2)-(n+2)-(T+1)-(T+1)) (4*(T+1)) with h5|h5
          · simp [h5,List.getElem?_replicate]
            omega
          · rw [if_neg (by omega : ¬x-(q+2)-(n+2)-(T+1)-(T+1)<4*(T+1))]
            rcases Nat.lt_or_ge (x-(q+2)-(n+2)-(T+1)-(T+1)-4*(T+1)) (T+1) with h6|h6
            · simp only [if_pos h6,←List.getD_eq_getElem?_getD,oneHot_get h6,decide_eq_true_eq]
              omega
            · rw [if_neg (by omega : ¬x-(q+2)-(n+2)-(T+1)-(T+1)-4*(T+1)<T+1)]
              have hh : (wireCodec .search q n T).size=q+2+(n+2)+8*(T+1) := by simp [wireCodec_size,tapes,outWidth];omega
              rw [hh] at hx
              simp only [List.getElem?_replicate]
              split <;> simp <;> omega

#print axioms listCodec_bits_replicate
#print axioms flatten_replicate_false
#print axioms simple_cells
#print axioms cfg_wire_exact
#print axioms simpleWire_length
#print axioms simpleWire_bit
end
end PaperI.HardNative
