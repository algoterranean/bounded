import CircuitCounting2626
namespace D2626
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1000000

-- A genuine counterexample in the historical FULL binary length
-- cut: the omitted output is retained merely by its bit length,
-- even without an FP method generating its representative.
theorem actual_cut_not_surj (t n g:Nat→Nat)(ht:Retained t)(hn:Retained n)(hg:Retained g)
    (stretch:∀ᶠ m in (U : Filter Nat),codeBits (n m) (g m)<(t m).size):
    ∃ (y:Nat→Nat)(hy:Retained y),(∀ m,y m<2^(t m).size) ∧
      ∀ (c:Nat→Nat)(hc:Retained c), (∀ᶠ m in (U:Filter Nat),c m<codeCap (n m) (g m))→
      cutCode prefixCode ![ofRetained t ht,ofRetained n hn,ofRetained g hg,ofRetained c hc]≠ofRetained y hy:=by
  classical
  have H : ∀ m,∃ y, y<2^(t m).size ∧
      (codeBits (n m) (g m)<(t m).size→∀ c<codeCap (n m) (g m),
        evalCode prefixCode ![t m,n m,g m,c]≠y):=by
    intro m
    by_cases hs:codeBits (n m) (g m)<(t m).size
    · obtain ⟨y,hy,hc⟩:=actual_missing_prefix (t m) (n m) (g m) hs
      exact ⟨y,hy,fun _=>hc⟩
    · exact ⟨0,Nat.two_pow_pos _,fun h=>False.elim (hs h)⟩
  choose y hy hmissing using H
  have hyret:Retained y:=retained_size_le ht (Eventually.of_forall fun m=>Nat.size_le.mpr (hy m))
  refine ⟨y,hyret,hy,?_⟩
  intro c hc hcb heq
  let xs:Fin 4→Nat→Nat:=![t,n,g,c]
  have hx : ∀ j,Retained (xs j):=by
    intro j;cases j using Fin.cases with
    | zero=>exact ht
    | succ j=>cases j using Fin.cases with
      | zero=>exact hn
      | succ j=>cases j using Fin.cases with
        | zero=>exact hg
        | succ j=>rw [Fin.eq_zero j];exact hc
  have hv:(fun j=>ofRetained (xs j) (hx j))=![ofRetained t ht,ofRetained n hn,ofRetained g hg,ofRetained c hc]:=by
    funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>rw [Fin.eq_zero j];rfl
  have hh:=cutCode_seq prefixCode xs hx
  rw [hv] at hh
  have he:=congrArg Subtype.val heq
  rw [hh] at he
  change ofSeq (fun m=>evalCode prefixCode (fun j=>xs j m))=ofSeq y at he
  have heU:∀ᶠ m in (U:Filter Nat),evalCode prefixCode (fun j=>xs j m)=y m:=(seq_eq _ _).mp he
  have hbad:∀ᶠ m in (U:Filter Nat), False:=by
    filter_upwards [heU,stretch,hcb] with m h1 h2 h3
    have hxv:(fun j=>xs j m)=![t m,n m,g m,c m]:=by
      funext j;cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>rw [Fin.eq_zero j];rfl
    rw [hxv] at h1
    exact hmissing m h2 (c m) h3 h1
  exact U.neBot.ne (eventually_false_iff_eq_bot.mp hbad)

#print axioms actual_cut_not_surj
end
end D2626
