import PaperIVDecimalEmit1088
namespace ATG.PaperIVCNFEmit1088
open scoped BigOperators
open ATG.PaperIVCoordinate1077 ATG.PaperIVCoordinate1087
open ATG.PaperIVDecimalEmit1088 ATG.PaperIVCoordinate1088
open ATG.PaperIVSeries1082.Word

theorem row_digit_bounded {n m : Nat} (F : CNF3 n m)
    (i : Fin ((n+n)+(m+m))) (j : Fin (n+m)) : rows F i j<10 := by
  have h := all_items_bounded F j
  change (∑ i, rows F i j)<10 at h
  have hh : rows F i j ≤ ∑ i, rows F i j :=
    Finset.single_le_sum (f := fun i => rows F i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hh.trans_lt h

theorem target_digit_bounded (n m : Nat) (i : Fin (n+m)) : targetDigits n m i<10 := by
  exact Fin.addCases (motive := fun i => targetDigits n m i<10)
    (fun j => by simp [targetDigits]) (fun j => by simp [targetDigits,Fin.addCases_right]) i

def rowRun {n m : Nat} (F : CNF3 n m) (i : Fin ((n+n)+(m+m))) : Run :=
  decimalRun (4*(n+m)+1) (List.ofFn (rows F i))

def targetRun (n m : Nat) : Run :=
  decimalRun (4*(n+m)+1) (List.ofFn (targetDigits n m))

def rowTicks (k : Nat) := (12*(4*k+2)+2)*k+4*k+2

theorem rowRun_exact {n m : Nat} (F : CNF3 n m) (i : Fin ((n+n)+(m+m))) :
    (rowRun F i).bits=word (4*(n+m)+1) (rowWeight (rows F) i) ∧
    (rowRun F i).ticks=rowTicks (n+m) :=
  decimalRow_word _ (row_digit_bounded F i)

theorem targetRun_exact (n m : Nat) :
    (targetRun n m).bits=word (4*(n+m)+1) (digitCode (targetDigits n m)) ∧
    (targetRun n m).ticks=rowTicks (n+m) :=
  decimalRow_word _ (target_digit_bounded n m)

/-- Emits the actual C1087 binary coordinate query, given the supplied
CNF's indexed decimal digit rows. Individual weights need not be
materialized as unbounded natural integers by this emitter. -/
def emitted {n m : Nat} (F : CNF3 n m) : List Bool :=
  unary (4*(n+m)+1) ++ unary (4*(n+m)+1) ++ unary ((n+n)+(m+m)) ++
  (targetRun n m).bits ++ (List.ofFn (fun i => (rowRun F i).bits)).flatten

theorem emitted_exact {n m : Nat} (F : CNF3 n m) :
    emitted F=cnfBits F := by
  unfold emitted cnfBits encode cnfQuery
  simp only [literalWeights,List.length_ofFn]
  rw [(targetRun_exact n m).1]
  have he : (fun i => (rowRun F i).bits)=fun i => word (4*(n+m)+1) (rowWeight (rows F) i) := by
    funext i; exact (rowRun_exact F i).1
  rw [he]
  simp [List.flatMap, List.map_ofFn, Function.comp_def]

/-- Total counted register passes for target and all item rows, plus
one linear output copy/header emission. This is a polynomial bound
for the emission stage given the actual digit rows, not a claim of
native parser or of a full single-tape transducer. -/
def emitTicks {n m : Nat} (F : CNF3 n m) : Nat :=
  (targetRun n m).ticks + (List.ofFn (fun i => (rowRun F i).ticks)).sum +
    (emitted F).length + 1

theorem emitTicks_exact {n m : Nat} (F : CNF3 n m) :
    emitTicks F=(2*(n+m)+1)*rowTicks (n+m)+8*(n+m)^2+16*(n+m)+7 := by
  unfold emitTicks
  rw [(targetRun_exact n m).2,emitted_exact,cnfBits_length]
  have he : (fun i => (rowRun F i).ticks) = fun _ : Fin ((n+n)+(m+m)) => rowTicks (n+m) := by
    funext i; exact (rowRun_exact F i).2
  rw [he,List.sum_ofFn]
  simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem emitTicks_bound {n m : Nat} (F : CNF3 n m) :
    emitTicks F ≤ 200*(n+m+1)^3 := by
  rw [emitTicks_exact,rowTicks]
  nlinarith [Nat.zero_le (n+m), Nat.zero_le ((n+m)^2), Nat.zero_le ((n+m)^3)]

#print axioms row_digit_bounded
#print axioms target_digit_bounded
#print axioms rowRun_exact
#print axioms targetRun_exact
#print axioms emitted_exact
#print axioms emitTicks_exact
#print axioms emitTicks_bound
end ATG.PaperIVCNFEmit1088
