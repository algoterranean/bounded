# D2130 — Original GLOBAL resolution soundness, actual native row step, paid SAT aggregation

**Global actual unchanged resCode assignment soundness is closed.** D2130 proves the full original resolution rule in the source object calculus and transfers it to the exact archived PrintedProvable. Together with D2114's input soundness and D2122's original differing-clock weakening, all three local rule semantics are now available without further logical premises. The explicit physical row induction step and auxiliary paid satisfaction aggregation are proved. Full global row induction and final native Q transport still remain; no conventional independence theorem.

## Original resolution

1. Primitive open ordinary IND proves generalized zero-tail persistence (zeroPersist_at): if k≤j and msp(a,k)=0 then msp(a,j)=0. D2098 saturation_dominance and actual positive-bit reflection imply bit_dominated_index: if a≤q and bit(a,i)=1 then i<|q|. Both original parents a,b and result are bounded by the unchanged physical resClock S(a+b+result).
2. Original resScan/step exact parity branches, guarded recurrences, and Boolean product-one descent imply previous flag and local result-mask literal equation at the half paid index. Actual open PIND (all_paid_resolution, paid_resolution_at) extracts the unchanged resLiteralAt(i) flag at **every arbitrary numeric address i<|clock|** when original resScan passes.
3. The actual original resCode composition includes both pivot presence flags and original resScan flag at its original clock. resCode_components extracts all three using actual Boolean proof, not standard evaluation.
4. From original satCode passing on both parents, D2122's actual witness helper extracts literal indices i,j; their actual bits are true and the above clock bounds place them in resolution scan coverage. If a parent's satisfying literal differs from its removed pivot, D2122's original local mask equation and survivor theorem show that literal is satisfied in the result. If both are removed pivots, the actual complementary flip relation proves their assignment-match flags cannot both be true. Thus one true result literal exists constructively and literal_to_satCode proves acceptance at the unchanged result's own paid clock. resolutionCode_source is the actual object proof:
    (resCode(a,b,r,p)=1 AND satCode(a,A)=1 AND satCode(b,A)=1) => satCode(r,A)=1.
   archived_resolutionCode is the exact archived printed-calculus theorem.

## Native proof row step (all three actual rules)

The source rowRule8_source preserves all seven original packed receipt/paid-index variables and adds an independent eighth assignment variable. rowAssignment_source proves that original proofCode passes at the actual paid row, together with three explicit prior satisfaction implications (base reference in range, first earlier row reference in range, second earlier row reference in range), implies current row satCode passes. Its proof uses primitive decoded rowRule and all three actual assignment semantics: input exact mask equality, original weakening soundness, original GLOBAL resolution soundness. archived_rowAssignment translates the real object derivation to old PrintedProvable. Prior implications remain explicit premises of the one-row induction step; they are not assumed globally.

## Auxiliary actual paid SAT aggregation

New helper Codes rowSatFlag and baseSatFlag read the unchanged packed masks using original rowField/sliceT and invoke original satCode. flagScan takes a Boolean flag Code at a paid numeric index, starts at 1, and multiplies the prior aggregate by the actual current flag. Generic flagStep_matrix, exact Boolean PIND, guarded parity recurrences and half descent are proved. flagAll_paid is actual open PIND extracting each flag=1 at an **arbitrary numeric index i<|q|** from passing flagScan at q. Unlike earlier paid prefix queries, numeric index i needs no separate paid carrier with length i. This applies exactly to both actual base and proof row masks, including archived_rowSat_flagAll and archived_baseSat_flagAll.

## Remaining native induction and proof transport

Next define a row-satisfaction scanner invariant over paid prefix q with *fixed physical full proof clock c*, original proofCode(c,...)=1, baseSat aggregate=1, and primitive |q|≤|c|. Base flagScan=1. For nonzero q its half p has |p|<|q|≤|c|. Use prior induction aggregate at p and numeric flag extraction for bounded parent pointers; use baseSat aggregate for input pointer. The actual rowAssignment_source at paid query p/current index |p| supplies current SAT flag. A flagScan guarded recurrence forward acceptance lemma then combines prior aggregate and current flag to conclude aggregate at q. Instantiating q=c proves all actual proof rows accepted under any base-satisfying assignment. Then original goal row reference equality transports target satisfaction. The remaining final Q-transport obligation includes original compiler/parser and witness assignment maps, exact physical record/clock, and the original conventional SAT decision statement, not a semantic-only substitution.

The D2082 source extension and D2106 exact proof transfer are unchanged; the historical Ax-only calculus alone is not claimed to derive these without printed ordinary IND. All proofs are actual object natural deductions, not Lean evaluation of standard integers or a truth oracle.

Controls separately verify exact resolution fixture, zero-tail persistence, and actual row/base aggregate on a tiny packed input. No finite check is a proof premise.

Replay: 32 D2130 named declarations; actual accepted resolution with four assignments, 1,024 zero-persistence cases, four true aggregate/row flags and two false aggregate flags. All pass.
