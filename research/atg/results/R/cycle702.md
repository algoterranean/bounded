# R702 — Executable fair source/ground enumerator for explicit universal U

Dependencies [L692](../L/cycle692.md), [Cycle698](../../UNIVERSAL_ROOT_BASIS_698.md), [R694](cycle694.md), [G687](../G/cycle687.md), [Z689](../Z/cycle689.md), [L596/L604](../L/cycle596.md), [R606](cycle606.md). Implements a recursively fair, structurally canonical actual source enumerator for finite helper basis H, twelve source arithmetic matrices, prior-only literal formations, all open transition-finder T_A sources, every ground substitution and every formed Wshort(c,t(c)) exclusion. Preserves exact R694 prefix and paper provenance. Computational finite-prefix checks do not authenticate arbitrary PV proofs, establish all-stage SAT, or prove L₂ independence.

## 1. Exact fixed H serialization

[h702.py](../../experiments/ground_stage/h702.py) emits 41 literal actual open theorem matrices for L692's H:
- 19 nonnegative discrete linearly ordered semiring/successor/order identities: associativity and commutativity, additive/multiplicative identities and zero product, distributivity, successor/add-one, successor nonzero/injective, reflexive/antisymmetric/transitive/total order, nonnegativity, discreteness x<y iff Sx≤y, and ≤/< preservation by addition.
- 7 half/parity/length facts: x=2half(x) or its successor; half of even/odd child; nonzero even and odd length increment; |0|=0 and |x|=0⇒x=0. Odd length includes parent0, even length explicitly guarded.
- 3 singleton facts for P=x#1: x<P, msp(P,|x|)=1, j<|x|⇒msp(P,j)=2msp(P,Sj).
- 12 actual helper matrices: Not606 two branch equations, Eq606 two, LE606 two, If606(0/1) two, Cap606 two, Pred606 zero and nonzero successor identity.

Each exact AST has actual original numeric vocabulary or named earlier formed helpers, variable list, source and paper proof citation (Jeřábek Def2.1/Appendix/Lemmas as L692, L612/E605 actual helpers). Split helper iff/otherwise into equivalent branch implications, ensuring exhaustive elementary Boolean/order cases. These are theorem consequences from original theory as in L692, newly serialized roots **conditional** independent source review pending. Hash/successful AST check not theorem authentication. Twelve actual base matrices from preserved independently reviewed arithmetic596 basis. Wshort606 and ValidShort606 exact reviewed Cycle618 paper correspondence unchanged.

## 2. Actual structural source enumeration

[enumerate702.py](../../experiments/ground_stage/enumerate702.py) starts from actual 135-symbol R694 formed library. Maintains prior signature and structural formation code map (L604). Candidate term declaration is finite well-typed body over earlier symbols and finite parameter tuple. Candidate guarded binary rec is tuple of earlier g,h0,h1,b with exact arities a,a+2,a+2,a+1. Compute same structural code as formation604; reuse existing symbol if identical, else deterministic name u702_<full-code> and verify all formation declarations. No duplicate by standard extensional meaning. Formed nullary terms treated as constants. New prior-only definitions emit literal base/even/odd (nonzero even)/unconditional bound matrices.

For each fixed actual open A(a,y) with equality/order atoms and Boolean connectives, external finite syntax recursion generates genuine characteristic from Eq606, LE606, Not606, multiplication, Or606 and elementary implication/iff expansions, as R694. Form actual J_A(a,y), zero base, bound y; on legal child t=2u (u≠0) or 2u+1, step chooses t iff A(u) true and A(t) false, otherwise retains z. Guards apply because z≤u≤t and chosen child fits bound. Actual open T_A source:

    [A(a,0) ∧ ¬A(a,y)] →
       [z≠0 ∧ z≤y ∧ A(a,msp(z,1)) ∧ ¬A(a,z)], z=J_A(a,y).

Genuine G687/R694/L692 paper theorem via one open PIND on displayed invariant; converse actual PIND by pure logic at z. Source root uses actual A formula, not opaque predicate; J code prior-only. Exact source IDs computed from AST/variable list. No internal universal formula-truth function or arbitrary theorem search. Binary logical constructors suffice for actual open formulas; n-ary AND/OR of ≥3 also generated, empty/singleton abbreviations expressible via true/false/binary. All actual numeric atoms included. Canonical alpha-renaming parameters a0,a1,… with distinguished y.

Full actual U is literal 12+H+all definitions+all T_A. L692 proves deductive equivalence with exact original numeric PV: recover open PIND by logic from T_A, sharp bounded quantifier elimination via actual length scan, ordinary successor induction by genuine dyadic finder from H singleton and derived PIND. This is mathematical prior theorem, not a formal proof generated here. No external theorem-prover oracle needed for enumeration, but actual theorem templates still require genuine review to claim machine authentication.

## 3. Fairness with expanding signature and large finite tasks

Round r≥1 launches four **finite immutable snapshot** iterator families:
1. All prior-only term/rec declaration candidates with arity≤r and body node size≤r, rec constituent matching arities, over current signature snapshot.
2. All open formulas with ≤r free canonical parameters plus y and syntax node size≤r over same signature.
3. All ground terms t(c) of size≤r over same signature, type exclusion; fresh generator c allowed only in grounding.
4. Every root schema in root snapshot and all exact variable-key substitutions by ground terms of size≤r, over same signature.

Use finite integer size-compositions and lazy Cartesian generators; term/formula leaves, application arity and size are explicit. At each tick launch the four new snapshot iterators then advance **every** still-live iterator once, retaining unfinished ones. Every tick finite, every prior iterator gets indefinitely many advances unless exhausted, and each finite snapshot never changes while traversed. Given any structural formation, earlier constituents/body symbols eventually available by induction on its finite dependency tree; choose sufficiently late r covering arity/syntax size, its candidate in finite snapshot eventually visited. Thus all prior-only actual codes eventually represented. Given any open A, choose later r covering symbols, parameters and size; its T_A generated. For any already registered schema and any exact ground substitution, choose later r covering all symbols and sizes of terms; included finite iterator eventually emits this instance. Every t(c) eventually gets type exclusion, including closed terms. This is actual fair countable enumeration, not a claim of fast completion for particular large finite root.

Distinct sources and exact substitutions have stable keys by source ID and canonical substitution, not merely shared resulting formula; existing embedded paper statements keyed by source AST/substitution. New record IDs deterministic source/substitution hash. Types keyed by literal formula. Existing R694 28 records and hashes unchanged prefix. New prior-only structural names deterministic full code. Longer-round reruns preserve earlier exact declaration/record order. Redundant R694 selected parser base/step paper consequences seeded without changing genuine consistency target.

Every source matrix arity-checked against exact signature; fresh c absent from universal schema, introduced only by grounding. Ground literal substitution validated with E597. New roots all explicitly conditional, existing reviewed registry untouched. Source outputs actual E597 external pv-ground-provenance-v1 wrapper with signature and schemas. E597 generic CLI uses old relation-type syntax; here actual numeric type roots validated separately before Encoder use, as Cycle618/R694. No fake theorem-status promotion.

## 4. Actual finite prefix and incremental CNF controls

Commands from atg:

    python experiments/ground_stage/h702.py
    python experiments/ground_stage/enumerate702.py --rounds 3 --tag u702_fair
    python experiments/ground_stage/enumerate702.py --rounds 5 --tag u702_fair5

Initial finite demo keeps exact R694 28-record stream prefix including selected parser/stream roots and Pstar exclusion, instantiates all 41 H matrices at c where variables present, generates actual T_A for A(a0,y): (y≤a0→ValidShort606(y)=1), grounds at c,c plus literal actual finder bound, and Pred606(c) exclusion. Advance fair scheduler. Three rounds: 153 formed symbols, 275 source schemas, 78 ground records, 11 live finite iterators. Five rounds: 168 symbols, 308 schemas, 81 records, 18 live finite iterators. All source schemas and literal ground substitutions validated. Exact 3→5 prefix verified for ground records and formed declarations. Fair rounds add further type exclusions (0,c,new genuinely formed nullary code) and exact arithmetic substitutions at standard/new formed terms. Artifacts u702_fair* and u702_fair5* retain full validated source basis, registry, manifest, structural library and events. No fake proof authentication or SAT claim.

Separately ran

    python experiments/ground_stage/enumerate702.py --rounds 3 --encoded-prefix 30

on the slightly earlier version before adding one optional generated finder bound grounding (does not alter first 30-record prefix). Preserved stream stage R694's exact 28-record clause/variable metadata; 30-record actual incremental encoded stage succeeded with 81 terms, 3,360 variables, 256,355 clauses, stable literal IDs via Encoder. Metadata u702_prefix_stage.json.gz and actual CNF plus exact encoded-prefix manifest/registry retained. Stage conditional, no SAT/UNSAT claim. Full later manifest can optionally encode with --cnf; cubic all-equality-triples expansion can dominate cost and memory, independent of logical source fairness.

## 5. Exact cofinal model correspondence and remaining gap

By §3 every genuine U root and every substitution by actual terms over c eventually present, each original-equivalent t(c) exclusion likewise. Equality reflexivity, symmetry (unordered atom), transitivity, function and relation congruence on all collected term/atom tuples are E597 literal clauses with stable earlier IDs; every finite tuple eventually appears. If every finite actual stage SAT, compactness gives consistent truth assignment to full infinite ground constraints. Quotient all terms over c by assigned equality, interpret functions by term application and relations by assigned truth. Congruence ensures well-defined. Every element represented by term; every universal root true on arbitrary domain tuple because exact instances eventually emitted. Thus model of U with ValidShort(c)=1, all Wshort(c,t(c))≠1; U's authentic equivalent-to-PV paper theorem and actual Wshort correspondence recover original no-witness type. Conversely genuine bare PV bad-type model supplies all finite satisfying valuations, including redundant genuine R694 paper roots. So source sequence logically suffices for PI203 exact all-stage criterion without arbitrary universal proof-search. It does not prove any full sequence SAT assertion under P≠NP or construct coherent supports. This is source/ground enumeration infrastructure; original fixed L₂ nonproof unresolved.
