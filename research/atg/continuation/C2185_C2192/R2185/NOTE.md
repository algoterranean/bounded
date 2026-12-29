# R2185 — Object verification of the complete original rectangular clock serializer

## Main result

R2177 proved the exact original R2161 inner row at all columns, including prior payload preservation. D2178 proved the genuine rectangular common cap. R2185 now closes the **actual original outer and whole pack** object derivations. The historical formed R2161 packCode(q,b,y,T) is unchanged. For every represented row carrier q and column carrier y, it returns a nonzero marked word W of exact length 1+|q|·|y|, with high marker at |q|·|y|. For T≥1, every supplied row-prefix carrier p with |p|<|q| and every numeric j<|y| yield

    bit(W, |p|·|y| + j) = rowBitCode(p,b,T,j).

Here rowBitCode is the exact historical R2153/D2034 original paid recurrence row access, not a semantic oracle. When |y|=T+1 every represented row has one hot bit at the actual returned capped power paidT(p,b,T), all other column bits are zero, and the hot index is unique. The original complete rectangle is now verified at the object-level formed serializer, rather than merely standard evaluation or local row tests.

## Equal-length carrier equivalence

D2170's onesOf(q)=pred(smash(q,1)) has exact length |q| and successor smash(q,1). Suppose |p|=|q| but the two unary smash values differ. If P<Q, actual successor order gives P≤onesOf(q). Yet onesOf(q) has length |p|, so Z2163's actual least-smash lemma gives onesOf(q)<P, impossible by antisymmetry. The reverse order is symmetric. Hence smash(p,1)=smash(q,1), the all-ones shapes are equal by successor injectivity, and D2170's actual onesCap equation transfers equality to the new cappedCode. R2169 then transfers it to the **unchanged original D2034 paidCode**, under T≥1, and actual original rowBitCode follows by congruence. This allows arbitrary represented same-length row carriers, not merely the literal prefix produced by outer recursion.

## Outer serializer and cap

The actual R2161 outerStep applies the exact inner rowLoop to the old marked accumulator, the fixed column carrier, and the prior row prefix. The original outer-loop notation equations are derived from the actual term/notation axioms; numeric cap guards remain in local rules until discharged. Under outerFit(q,y,C): 2+|q|·|y|≤|C|, actual open object PIND gives nonzero output with length 1+|q|·|y|. At each nonzero carrier step, original half q contributes one fewer row; primitive source multiplication by successor gives exact one-row growth. R2177's row fit guard follows, hence all its real content and preservation facts apply. The strict length numerical cap lemma proves the actual local notation cap, not a standard-runtime assumption.

For all covered cell coordinates, a second PIND splits |p| into equal to or less than the previous row count. Equal: use the actual new-row index offset, R2177's all-column theorem, and same-length recurrence invariance. Less: primitive successor/multiplication/addition inequalities prove the old cell lies below the previous payload marker; R2177's lower-bit preservation and induction give the old value. Base zero rows is vacuous. This produces archived cell proof independent of any external bound on internal q.

The exact packCode composition uses C=2·smash(q,y). D2178 rectangle_at yields |smash(q,y)|=1+|q|·|y| and C=smash(smash(q,y),1). Thus actual object arithmetic proves |C|=2+|q|·|y|, satisfying outerFit unconditionally for these explicit carriers. Exact full pack length, nonzero result, high marker and all cells are derived. Additional one/zero equivalence, explicit paid hot-column existence when |y|=T+1, and row uniqueness follow using R2177's object row-bit correctness.

## Remaining scope

The object cell theorem is indexed by arbitrary **supplied** row carrier p with |p|<|q|, not a theorem producing such a carrier for every arbitrary numeric i<|q|; standard coverage is immediate and R2161 proves the full original standard historical clock codec/acceptance. For the original physical degree, row count is the marked degree length d+1, and physical elapsed history supplies the column carrier of length T+1 as D2178 established. No unpaid binary T-to-unary conversion is used. Complete object decoder agreement with the actual original packed-clock checker and full five-frame original Q transport remain separate; D2186 investigates the exact formed validator and frame integration. This does **not** establish ordinary PV independence or the conventional D equivalence on its own.

## Verification

Pinned Lean 4.26.0, fresh historical Z2163 baseline, exact R2169 and R2177 modules rebuilt; exact D2178 actual module independently compiled in this loop. New files OuterObject, OuterBits, PackObject combine into one actual role module. 32 named Lean checks, all ordinary propext/Quot.sound, no sorryAx. Direct eager historical AST controls: 64 same-length recurrence cases (including unequal bit patterns), 45 complete literal formed packCode rectangles, exact high marker, length and chronological per-cell values. No synthetic surrogate. Run replay.sh; existing exact verified modules may be reused. No commit/push.
