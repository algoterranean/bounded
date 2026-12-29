# R2377 — Supplied full-history binary-state / column-major native representation invariance

## Result

For the actual historical PaperI five-work-tape **decision** tableau (G2004 / ROOT1264, not a generic simulated program), there is a bidirectional bounded-comprehension change of coordinates to a compact binary-state, column-major full tableau. All native machine table bytes, marked raw input and elapsed time are identical. The alternate tableau stores the same supplied binary rank header, one binary state row instead of a one-hot state field per time, all five one-hot work heads and the input one-hot head transposed by time, and all actual two-bit tape trits as separate bitplanes, also transposed by time. It is still a full rectangular record, not a succinct history or an oracle.

The exact formulas below are Sigma_0^B in the original V^0 language: only bounded numeric quantification, +, multiplication, bit queries and comparisons. Comprehension gives the translated **represented** word, including in a nonstandard model. In particular the corresponding alternate first-terminal UDec' is equivalent to the literal UDecI of PaperIActualDecisionSyntax.lean, with the same legal-code/raw-valid guards and same RawSatI assertion. Keeping the original supplied clock fields also gives the corresponding TDec'/TDec or exact G2004 marked Q transport. Neither direction infers a represented clock from an arbitrary unclocked trace or proves conventional D independent. Full historical object-PV syntax and arbitrary compressed certificates are not claimed.

## 1. Exact coordinates, paid shapes

Pin historical PaperI.lean Native packedCodec/packTrace/checkPackedTrace for .decision, actual native transition table header q (q live states, YES=q, NO=q+1), original binary rank header R with q+2 rows of b=width(q) bits, raw payload length n, elapsed T>=1, m=T+1. Work tapes are trits 00/01/10, 5 heads and 5 tapes, each paid width m. Input head has n+2 places (two endmarkers); old state vector width q+2. The rank prefix h=(q+2)b remains unchanged; no reconstruction of a binary integer from an exponential-length word is used.

Old row width p=q+2+(n+2)+15m, old length h+mp+1. Old time t, coordinate c has actual address h+tp+c. The exact PaperIRankFormula.dynState, dynIn, dynHead and dynCell addresses match these:
* state s at c=s;
* input head i at c=q+2+i;
* work head (k,i) at c=q+2+n+2+km+i;
* cell (k,i,j) at c=q+2+n+2+5m+2(km+i)+j, j=0,1 (big-endian trit).

In alternate A use width a=b+(n+2)+15m, length h+ma+1. Transpose column c and time t to address h+cm+t. Coordinates:
* binary state bit j at c=j<b;
* input head i at c=b+i;
* work head (k,i) at c=b+n+2+km+i;
* cell bitplane (k,j,i) at c=b+n+2+5m+(2k+j)m+i.

Both have final true marker exactly at last position. All displayed bounds are terms in supplied numeric q,b,n,T. Require positive q,b,T and exact marked shapes before interpreting. Each dimension individually <= supplied word length on a valid shape; each output length <= a fixed polynomial in total supplied lengths (even alternate -> old with q larger than b). E is the actual marked machine, F original raw marker, and no new code or input formula is compiled. Standard a<=p, with strict inequality for q>=1.

## 2. Bounded coordinate dictionaries (actual rank prefix, no exponentiation)

Write R(s,j) for supplied prefix bit at sb+j. Native PaperIRankFormula rankFormula verifies zero rank row, non-overflow binary successor between adjacent rows via one pivot, and last rank leading bit (see BinaryInc/PivotAt and staticFormula). The same bounded rank and actual native code static checks are used in either representation. For pairwise uniqueness, adjacent non-overflow increment has a first differing pivot with 0->1; hence strict lexicographic increase. Bounded lex order uses existence of one difference and bounded equality of all smaller positions. Transitivity follows by comparing the two pivot indices: the smaller difference determines the composite first differing bit; equality of pivots would require the middle bit both 0 and 1. Bounded induction over ranks therefore proves every earlier row strictly lex smaller than every later row, hence injectivity, with no use of a numeric exponential. One may explicitly include the equivalent pairwise distinctness check in both guards if using a relational rather than canonical rank encoding.

Define S_A(t,s) ≡ forall j<b [ A(h+jm+t) iff R(s,j) ]. It is bounded. Alternate shape requires exists s<q+2 S_A(t,s) for every t<m. Rank injectivity gives uniqueness. Forward W->A:
* copy rank prefix;
* binary state A(h+jm+t) iff exists s<q+2 [ W(h+tp+s) AND R(s,j) ];
* all head/cell columns simply copy exact W addresses above, moving trit bits into planes;
* append true marker.

Reverse A->W:
* copy rank prefix;
* one-hot state W(h+tp+s) iff S_A(t,s);
* copy all head/cell fields at exact inverse addresses;
* append true marker.

These are literal bounded formulas (for any output bit x one disjoins its coordinate cases with bounded witnesses t,c,k,i,j for the polynomial address equation; no variable-string quantifiers). Uniqueness of quotient/remainder addresses follows from ordered arithmetic, e.g. if c<d and t<m, h+cm+t<h+dm+u for all u>=0, then equality forces c=d,t=u. The analogous row-major identity and bounded quotient/remainder existence are available by bounded induction/least witness (or by direct contiguous interval coverage induction), not by unbounded minimization. The fixed five tapes/trit bits use finite cases. Thus exact marked output is a comprehension of length h+ma+1 or h+mp+1. V^0 proves each coordinate identity; true terminal marker gives actual full length, not merely <= declared bound.

From one-hot old state and injective rank, S_A(t,s) iff old state bit at t,s is true. Conversely on rank-matching alternate state, its recovered one-hot index reproduces each actual binary bit. Every transposed head/cell bit is reproduced by inverse addresses. This proves roundtrip equality of actual packed words, modulo the standard marked-string extensionality, with no need to execute even one machine transition.

## 3. Exact first-terminal formula transport

Define alternate firstRecord' by the same static-machine clause, rank check, raw marked input clause and local row constraints as PaperIRankFormula.validNativeTraceFormula .decision plus PaperITerminalFormula.liveFlags and flag(v), using S_A in every state-bit occurrence and the above direct alternate head/cell accesses. The old packed length gate is replaced by alternate length gate; rank header and final marker are the same. Equivalently, take the actual bounded syntax firstRecord, replace every bit occurrence of its history string Z with the bounded inverse coordinate predicate above, and len(Z) with h+mp+1. Add alternate shape (including unique rank match) and marker. This is a literal finite structural substitution, not evaluation of arbitrary object-language formulas; under bound-variable shifts all supplied q,b,n,T are retained.

Local initial conditions are unchanged: state/head all 0 and all tapes blank. At consecutive t,t+1, same rank state, same input head and 5 one-hot work heads, identical actual scanned input symbol and trits select exactly the same literal machine row (972 rows per live state). Its destination matches the same next state by S_A, writes operate on the same trit bits, and head movement/clamps (input 0..n+1, work >=0) use the same coordinates. Every unchanged cell condition transports bitwise. Thus each local clause, including first terminal 0<T, all t<T live, t=T state q or q+1, is preserved. Alternatively finite induction on the bounded formula syntax proves truth under inverse comprehension, including all quantified coordinates. This supplies a concrete mathematical object-V^0 comprehension argument for the specified alternate syntax, not a Lean kernel theorem about a fully elaborated syntactically substituted Formula AST.

In any V^0 model M, for unchanged literal A-code, V-input, witness q,b,n,T and sign v, an alternate firstRecord' implies actual PaperI.TerminalFormula.firstRecord v via represented reverse word Z. Conversely from a genuine original firstRecord, rank injectivity and genuine one-hot states justify the forward record and same constraints. No new positive assignment is guessed.

Define UDecI' by substituting TerminalI' (exists same dimensions and alternate record) for TerminalI in the exact PaperIActualDecisionSyntax UDecI. ValidDecCodeI and RawValidI, plus YES ∧ RawSatI / NO ∧ ¬RawSatI remain literally unchanged. Hence V^0 has UDecI' iff UDecI on this representation (and equally in an extension). For TDecI' retain the original clock formula and keep its actual carrier fields, T and unary/internal degree unchanged; same implication then gives TDecI' iff TDecI. For the original historical G2004 marked Q, its exact checked capped clock recurrence is untouched; preserve YES separate assignment / NO submitted-challenge rejection and guard, hence Q' passing iff Q passes after supplied-history projection. If D' has the same quantifier order and raw guards as D, this is the conventional D bridge for these two explicit full-history codecs. If D' omits the clock or changes malformed-input guards or the SAT verification relation, only the corresponding UDec consequence with the common raw-valid guard is established. A clock-free source does not guarantee existence of a uniform degree or paid capped power sequence; no such inference made.

## 4. Actual tests and local Lean checks

Python uses actual pinned G2004 historical codec, actual five-tape machine parser and literal transition execution from C1201. Forward and reverse are only coordinate accesses, never replay. A separately implemented column-major checker decodes each literal state by rank match, selects true previous machine transition and validates every actual cell/head/first-terminal condition; it does not call the forward/reverse maps nor original checker. Across 48 actual randomly action-populated literal chain-machine codes, legal SAT raw formulas, both terminal signs, states 1,2,3,5,9,17: 344 physical rows, 148112 coordinate bits paid across both formats, 144 actual historical clock/sign checks, 9572 mutation comparisons including corrupted ranks/state/head/cell/markers, wrong lengths and huge dishonest elapsed claims. These validate physical semantics and the exact finite codec; deliberately false NO cases check submitted invalid challenge vs actual satisfying challenge, not universal correctness of the example machine.

Translate.lean checks both rank-state roundtrip pointwise under injectivity, transpose and cell bitplane inverse, column-flat address injection and bound, first-terminal transfer and same supplied clock/Val conjunction. Eight declarations, four axiom-free, remainder only propext/Quot.sound; no sorryAx. The full syntactic V^0 formula elaboration and formal proof of rank lex induction in existing model library are not kernel-mechanized in this cycle. The explicit bounded formulas and argument above specify the formalization target. No general compressed trace to full trace map and no conventional independence conclusion. No commit/push.
