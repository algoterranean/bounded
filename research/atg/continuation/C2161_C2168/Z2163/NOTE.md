# Z2163 — Actual primitive high-append object arithmetic, exact two-carrier product and original formed builder step

**Result.** The arithmetic bottleneck identified in Z2155 is now substantially closed in the historical printed object calculus. Uniform high append at the actual paid coordinate proves **every earlier bit preserved, actual new bit, next-prefix zero residual (fit) and exact cap**. The proof uses the *original* Z2155 two-carrier weight smash(old,1)·smash(p,1), not a substitute numeric power oracle or an alternative carrier supplied by an external witness. For the actual formed builder gateValue (unchanged tag/read/AND/XOR code), all local step arithmetic obligations and old/new bit identities are verified, with archived closed transfer. Remaining: instantiate these proved step lemmas in the actual bounded-notation generator's recursive guards and open PIND (including base and complete history field packing) and prove actual generated birth/classifier tables. None of this is claimed to establish unrestricted PV independence.

## Primitive tail arithmetic

Use actual intrinsic length, msp and smash terms and the D2082 primitive-L ordinary successor IND fragment with D2106 exact historical printed transfer. No quantifier or arbitrary new FP term is smuggled into these IND formulas.

Tail.lean derives:
- addition with successor on left, and arbitrary numeric tail-half composition msp(msp(q,i),1)=msp(q,i+1), by actual primitive parity and digit-tail uniqueness;
- actual printed smash zero and half recurrence directly from basic12;
- for i≤|q|, |q|=i+|msp(q,i)|. Ordinary source induction on numeric i: initial msp-zero and ordinary zero addition; if i+1≤|q|, prior equality and i≠|q| imply current tail nonzero, actual length-half law and successor addition propagate. If i<|q| the tail cannot be zero. This is a primitive IND derivation, not standard length arithmetic asserted externally;
- for i≤|q|, msp(smash(q,1),i)=smash(msp(q,i),1). Ordinary IND uses previous identity, nonzero current carrier tail for the next step, actual smash-half twice-doubling and actual digit-half uniqueness. Consequently every bit below |q| of smash(q,1) is zero and its exact tail at |q| is one, via previously proved self-saturation and smash-zero. All indices arbitrary numeric, not separate paid unary witnesses.

Append.lean derives actual primitive double distributivity over addition, even-digit addition (both possible low digits of the other operand), and exact msp-add identity for high add:

    i≤|q| ⇒ msp(A+smash(q,1),i)=msp(A,i)+msp(smash(q,1),i).

The ordinary IND step uses the even tail of the weight, exact actual parity decomposition of A at i, primitive digit-even addition, and actual tail-half uniqueness. Hence for every numeric i<|q| the high append preserves A's actual bit at i, with no fit premise needed for low-bit preservation. Under msp(A,|q|)=0 it sets actual new tail/bit to 1. Derive zero tail implies |A|≤k (otherwise tailLen and nonzero contradiction). Then |A|≤|q| implies A<smash(q,1): assuming reverse order, D2098 saturation dominance makes smash's tail at |A| zero, D2130 zero persistence makes it zero at |q|, contradicting exact top-tail one. D2154 primitive add monotonicity plus 2s=s+s gives original next numerical cap A+smash(q,1)≤2·smash(q,1). The key prior-bit, top-bit and cap results are all archived object derivations.

## Actual product weight and next carrier

Product.lean proves primitive (2a)·b=2(a·b), then actual shifted(q,X)=smash(q,1)·X satisfies msp(shifted(q,X),i)=shifted(msp(q,i),X) for i≤|q| by the same actual shift-tail ordinary induction. At top |q| the tail is exactly X; when X≠0, |shifted(q,X)|=|q|+|X| by tailLen and exact zero-tail contradiction. Actual open PIND on q proves smash(shifted(q,X),1)=smash(q,1)·smash(X,1) for X≠0. In the nonzero q half step the shifted carrier doubles; exact tail and nonzero shifted proof justify actual smash-half, and the previous equality yields the product. No multiplication power law assumed.

Construct actual formed combined(q,p)=chooseT(eqT(p,0),q,shifted(q,p)). Using both actual equality-code branches, including p=0 (length zero, smash one, primitive multiplication-by-one), prove its length is exactly |q|+|p| and its smash exactly smash(q,1)·smash(p,1). Transport all single high-append laws to the *unchanged Z2155* weight at this combined coordinate. No extra combined carrier is supplied to the actual generator: this term is only used inside the proof.

Ordinary primitive addition associativity and right-double multiplication prove when cur≠0 and msp(cur,1)=p, the actual next Z2155 weight is exactly twice current weight and next position is exactly oldwidth+|cur|=oldwidth+|p|+1. For either Boolean gate output e and actual current residual msp(A,oldwidth+|p|)=0:
- actual step A+e·oldweight is ≤ actual next numerical cap;
- its residual at oldwidth+|cur| is zero (e=0 by zero persistence, e=1 by exact new top-tail=1 and next tail zero).
No unknown exponent transfer or physical clock assumption enters these derivations.

## Actual Z2155 builder term

BuilderBridge imports the exact prior formed Builder.lean with only baseline module locator changed. Its gateValue actual packed plan fields, actual tag comparisons, nested chooseT, actual AND/XOR are proved Boolean by the old object lemmas. The prior extendStepTerm is definitionally equal to the actual new verified builderStepR expression, not a reimplemented generator. Object split on this actual output bit gives cap/next-fit under prior fit and cur's actual half relation, arbitrary prior-bit equality, and actual new bit equals the very gateValue expression (including zero). Archived printed proofs for exact builder step fit/old/new checked.

This closes the arithmetic and local bit-transfer *derivations* previously left as standard semantics. It does not yet assemble the guarded extendCode notation equations into one full uniform object PIND on actual returned prefix states; base bound, actual recursion instantiation, history-field packing and global birth/classifier delivery remain next. The Z2155 chronological coverage theorem can then consume the resulting actual trace facts. No assertion arbitrary native raw source or full E/U/R Q integration.

## Verification

51 named new Lean declarations (Tail9, Append14, Product19, BuilderBridge9), all ordinary propext/Quot.sound only, no sorryAx. Fresh full historical baseline exact D2154/Z2155 extracted, role modules compiled separately; prior Builder exact module reloaded (inherited names not counted). Controls exhaustively check 385 primitive smash-tail cases, 2,731 single-append cases, 18,020 two-carrier weighted steps including p=0 and both even/odd nonzero next carriers, both e=0/1, actual fit, cap, old/new bits. Actual old Z2155 emitted intrinsic builder/history Code exercised on original two-bit AND then XOR plan, all four assignments, eight direct calls exact output/history. Finite controls are not proof premises. Replay ./replay.sh. No commit/push.
