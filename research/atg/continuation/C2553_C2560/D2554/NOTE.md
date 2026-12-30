# D2554 — literal dependent proof-stream induction and genuinely formed paid radix compiler

## Main new theorem

The D2546 signed-table construction is topological: a negative node's proof references earlier local clauses, and its next row depends on the entire already-produced prefix of the proof database. Earlier G2420 collection only packed independently available witnesses R(i,w), which did not justify dependent proof assembly. This cycle proves **dependent** sharply bounded collection using the actual earlier binary-hull PIND theorem and explicit fixed-radix encoding; constructs genuine intrinsic historical LPV terms for append, prior-prefix, digit extraction and paid numeric-index-to-clock; and defines the literal strict bounded existential signed table formula with a sharp universal over its actual dependent row checker. The standard semantics of that literal formula are proven. This removes the need for a separate opaque global table-checker FP symbol and makes the internal proof bound explicit. It does not finish the actual local native row checker Code or prove its append correctness universally inside bare S₂.

## 1. Dependent stream instead of independent collection

For radix B>0 with row digit <B, prefix p of k rows satisfies p<B^k. Earlier DB prefix before row i is exactly prior(B,p,i)=p mod B^i, and its current row is digit(B,p,i)=floor(p/B^i) mod B. Define

  ChainCheck(B,k,p,R) :=
     p<B^k AND for every i<k, R(i, prior(B,p,i), digit(B,p,i)).

The checker R may depend on source and the actual earlier packed proof database, not on a fixed independently supplied sequence of row witnesses. Appending w creates p'=p+w B^k. For every i≤k, prior(B,p',i)=prior(B,p,i) by divisibility B^i|B^k; for i<k old digit is exactly preserved (G2420's existing radix theorem); at i=k prior is literally p and digit is w. Thus any actual new local check R(k,p,w), together with w<B and old ChainCheck, implies ChainCheck(B,k+1,p',R). Conversely truncating a checked stream to any j≤k preserves the exact prefix checks and row digits. DependentPack.lean proves these finite arithmetic statements directly, not via proof soundness.

Use G2420's actual Hull, PackOps, Strict and strict_PIND semantics. Given represented target-clock word t, represented radix B>0, represented local source R, and exact literal Cook test for ChainCheck, assume only the **dependent local extension law**:

  for every represented i,p with i<|t| and represented valid ChainCheck(B,i,p,R),
     there is represented w<B with actual R(i,p,w).

The law requires the actual earlier pack, not a nonuniform selection of all future rows. Define induction predicate “exists represented p satisfying ChainCheck with k=min(|x|,|t|)”. Start 0. On halving step, length increases by exactly one until target cap; after saturation retain previous table, otherwise take local checked w and exact append. The represented append uses G2420 PackOps with index bounded by the actual clock word bit length. Actual G2420 strict_PIND yields full represented checked chain of |t| rows. This is the needed dependent analogue of G2420's earlier independent sharply bounded collection. Hull strict PIND itself was derived from actual solver/representation/compiler interfaces in G2420; not an unconditional construction of an arbitrary S₂ model. Crucially no assumption of a preformed full signed table, or simultaneous collection of its outcomes independent of previous rows.

## 2. Actual formed binary PV pack terms

The functions of §1 now use actual intrinsic BinaryPVFormation.Code/Term on a power-of-two radix, rather than assuming arbitrary numeric exponent FP. Let width carrier w be a represented word with b=|w|. Choose B=2^b. Let x be a represented step-clock word with k=|x|. The actual formed smash quota sh(w,x) is 2^(b k)=B^k. This pays both width and record count physically: b,k are bit lengths, not arbitrary represented numeric magnitudes. To allocate a single full pack of t rows (where target is a represented word with length k) the actual numeric bound is sh(w,t), bit length b|t|+1. Any record of ≤b bits can be stored; the source's polynomial annotation/fragment-size bound supplies w (unary width marker if desired). One slot can contain one signed table record, or a polynomially bounded checked proof fragment; precise local decoding determines R.

The new FormedPack.lean implements actual historical LPV terms:

- quota(w,x) = smash(w,x);
- appendCell(w,x,p,r) = p + r*quota(w,x);
- priorCell(w,x,p) = p mod 2^(b|x|), via the historic NativeVerifier2430 low-bit notation recursion on half of the actual smash word (bit length b|x|);
- digitCell(w,x,p) = low b bits of msp(p,b|x|);
- clippedClock(c,i) is an actual bounded binary-notation recursion over represented clock c: step adds a single one bit if the next length≤numeric requested index i, otherwise leaves previous state; cap is the actual smash(c,1). Its returned word has bit length exactly min(|c|,i). No unbounded 2^i operation. This provides a genuinely paid numeric-index-to-clock conversion.
- priorIndex(w,c,i,p), digitIndex(w,c,i,p) use clippedClock. Exact prior/digit of §1 are recovered whenever i≤|c|. They are total formed functions even outside this bound (clip instead).

Lean checks quota, append, prior, digit exact natural interpretation of the **actual formed terms**, clippedClock exact length, numeric index exactness, and that formed append satisfies actual dependent ChainCheck. In particular a record width b and paid target |t| permit one explicit represented cap in the ordinary binary language. These are not proof checker machine-time estimates or an unfounded call to exponentiation.

## 3. Literal historical object syntax

LiteralChain.lean imports the real BinaryPVProof/FOL and defines a strict bounded existential table formula in actual finite de Bruijn contexts: ∃p≤cap with the selected formed checker Code true on current counter and source. It defines actual local base and universal append laws with formed next/init Codes and literal parent substitution x→msp(x,1). Its arbitrary Structure theorem shows that satisfaction of these local formulas and the literal strict PIND instance implies satisfaction of the full table formula. This is actual language semantics; not an axiom asserting all table checks or a theorem providing the still-unknown local checker.

ChainFormula.lean goes further, eliminating the opaque global checker Code: for an actual formed local row checker R:Code 4 on (i, earlier pack, current digit, source), define the literal sharp formula chainAt(w,x,p,s):

  p+1≤quota(w,x) AND
  ∀ i (i+1≤len(x) → R(i,priorIndex(w,x,i,p),digitIndex(w,x,i,p),s)=1).

This is sharply bounded verification, with the prior p normalized by the actual radix, not a consultation of some external semantic proof relation. The only opaque Code parameter is the local checker itself, not the full table. Literal signedTable uses ∃p≤quota(w,t) and this chainAt with counter clipped at min(|x|,|t|), in context x,source,width,target. This is strict bounded existential with sharp local scan, fitting the intended S₂¹ strict Σ1b class. Kernel proves **exact standard semantics** equals existence of p under the actual numeric cap and dependent ChainCheck of §1 with local evalCode R. This is a real syntax/formula connection; not a proof that arbitrary model interprets R as the desired native ER/EF checker, nor general S₂ proof of the local extension law.

## 4. Application to D2546 exact source annotation; what remains

For the fixed annotated full tree, choose record order (leaf/interior state and proof-step offsets) in topological order. Each local row stores either actual positive functional vector plus checked matrix data, or negative proof fragment plus actual clause indices. R must check that row against the exact older packed database: local matrix identities, literal raw proof-step checker, and source fragment binding. D2546's actual native extension-free relocation theorem means a stored fragment can reference an actually embedded older database; source prologue allocates every shared boundary wire and proof fragment is extension-free. The new priorIndex/digitIndex supply all needed represented prefix and lookup operations and formed append proves earlier data unchanged. A fixed polynomial number of row/state/pair operations determines physical clock length, and one explicit polynomial-size width marker pays each cell. No unpaid numeric proof bound or simultaneous all-proof collection is assumed.

This gives the following **exact additional premise** for the arbitrary internal model: a formed Code R for that native local verifier (and actual proof-record parser/codec bridge), actual LPV object proof of the local checked-row total extension law with the provided valid annotation, and ordinary EF bridge if final target wants EF instead of ER. Under these local obligations, the dependent sharply bounded existential induction gives full table in the intended S₂ model, with one explicit smash cap on the packed word. In full U_FP models standard verified feasible implementations may supply true-open laws; bare S₂ does not automatically inherit them. The prior independent collection lemma was insufficient because proof clause references are dependent; this cycle closes that specific logical/formed indexing gap, not merely another static benchmark. Remaining work is actual local formed native row checker/splice and object-theory verification, not another global PIND schema or assumed arbitrary collection.

The projected global formula's terminal signed checker still must verify the actual prefix target and raw Val or chosen EF proof. Native ER run relocation from D2546 and R2553 byte-checker work are distinct. No proof of arbitrary strict Σ1b source annotations, global EF completeness, unrestricted BRCP, Oliveira 5.15 or conventional P/NP independence. No push.

## Verification

DependentPack.lean: four clean printed checks (prior append, chain extension, chain truncation, actual represented dependent collection), independently rebuilt G2420 PIND and Collection. LiteralChain.lean: three clean checks for actual historical FOL semantics of local append/PIND. FormedPack.lean: eight clean exact formed term checks including paid index clock, prefix/digit and chain append. ChainFormula.lean: two clean standard syntax/semantics checks. All 17 named checks pass pinned Lean 4.26.0 with actual recovered archive/pinned Mathlib dependencies, ordinary foundational axioms only, no sorryAx. No new Python tests claimed; proof kernels are the result.
