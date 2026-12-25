import PaperISparseNativeClock1075
import PaperIHorizonRecords1072

/-! The standard lower assertion also excludes ordinary eventually bounded
native algorithms, not merely a globally predeclared inclusive clock.
Finite exceptions are absorbed into a single positive coefficient, without
changing the fixed polynomial exponent or the machine. -/
namespace PaperI.SparseAsymptoticClock1075
open PaperI.Native PaperI.SparseEnumeration1072 PaperI.SparseNativeClock1075
open ATG.PaperIHorizonRecords1072
noncomputable section
set_option maxHeartbeats 700000

theorem finite_bound (f:Native.Bits→Nat)(l:List Native.Bits):
    ∀ w∈l,f w≤(l.map f).sum:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    intro w h
    rcases List.mem_cons.mp h with rfl|hm
    · simp
    · simp only [List.map_cons,List.sum_cons]
      have hh:=ih _ hm
      omega

/-- A total conventional native computation with eventual ordinary O(n^s)
stopping time yields one actual uniform coefficient c for (n+2)^s. -/
theorem absorb_finite_prefix (s:Nat)(f:Native.Bits→Nat)(c N:Nat)
    (h:∀ F:Native.Bits,N≤F.length→f F≤c*(F.length+2)^s):
    ∃ d:Nat,0<d∧∀ F:Native.Bits,f F≤d*(F.length+2)^s:=by
  let b:=((allWords N).map f).sum
  let d:=b+c+1
  refine ⟨d,by unfold d;omega,?_⟩
  intro F
  by_cases hn:N≤F.length
  · exact (h F hn).trans (Nat.mul_le_mul_right _ (by unfold d;omega))
  · have hb:f F≤b:=finite_bound f _ F (words_mem N F (by omega))
    have hp:1≤(F.length+2)^s:=Nat.one_le_pow _ _ (by omega)
    exact hb.trans ((show b≤d by unfold d;omega).trans
      (by simpa using Nat.mul_le_mul_left d hp))

/-- Even a native solver whose actual terminal times are merely eventually
bounded by c*(len+2)^s and are correctly terminal for all short words
cannot decide D_s. The stopping-time function need not be computable. -/
theorem no_asymptotic_solver (s:Nat)(E:Native.Bits):
    ¬∃ f:Native.Bits→Nat, (∀ F:Native.Bits,term E F (f F) ∧ yes E F (f F)=D s F) ∧
      ∃ c N:Nat,∀ F:Native.Bits,N≤F.length→f F≤c*(F.length+2)^s:=by
  rintro ⟨f,h, c,N, hb⟩
  obtain ⟨d,hd,hD⟩:=absorb_finite_prefix s f c N hb
  exact no_bounded_earlier_solver s E d hd
    (fun F=>⟨f F,hD F,h F⟩)

#print axioms finite_bound
#print axioms absorb_finite_prefix
#print axioms no_asymptotic_solver
end
end PaperI.SparseAsymptoticClock1075
