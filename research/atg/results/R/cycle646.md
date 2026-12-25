# R646 · Exact elapsed-capped Ackermann polynomial comparator

Cycle646. Dependencies [R638](cycle638.md), [R630](cycle630.md), [Cycle642 tower theorem](../../BOUNDED_HIERARCHY_TOWER_642.md), [Cycle644 handoff](../../CYCLE_644_HANDOFF.md), E613 and L612 packing/guard helpers. This report supplies an actual polynomial-time comparator for a new cofinal degree family, with the original early-native proof checker. The separate universal PRA and fixed-term runtime/diagonal audits are L644/E645/G647/Z649.

## 1. Mathematical recurrence and exact saturation

Use precisely the standard two-argument Ackermann–Péter recursion on natural arguments

    A(0,x)=x+1
    A(k+1,0)=A(k,1)
    A(k+1,x+1)=A(k,A(k+1,x)).

Let M=actual elapsed tally length ≥0. No ordinary Ackermann value is supplied as data. Put s_M(t)=min(M,t). For M≥1 define a finite capped table, rows k≥0 and columns x=0..M, by

    r_0[x]=s_M(x+1)
    r_(k+1)[0]=r_k[1]
    r_(k+1)[x+1]=r_k[r_(k+1)[x]]    (0≤x<M).

For M=0 take all rows [0] (equivalently use r_k[s_M(1)] in the zero-column rule; works also for M≥1). Every entry is in [0,M], each lookup index is within the actual finite row, and all data dependencies are to the previous full row or immediately previous current cell. A true uncapped value ≥M can be replaced by M without corrupting later capped lookups.

Proof of that last claim: for every k,x, A(k,x)≥x+1 by induction on k and then x. Base k=0 equality. Given previous level, A(k+1,0)=A(k,1)≥2, and step A(k,A(k+1,x))≥A(k+1,x)+1≥x+2. In particular x↦A(k,x) is strictly increasing, but only its inflationary bound is needed here. Thus

    s_M(A(k,s_M(t)))=s_M(A(k,t))

for any t: at t≤M direct equality; if t≥M both A(k,t)≥t+1≥M and A(k,M)≥M+1; M=0 trivial. **Double induction**: r_0[x]=s_M(A(0,x)); assuming previous row exact, zero column equals s_M(A(k,1)) for M≥1 by row rule; for M=0 all capped values zero. If current column x exact, then its next value is

    r_k[r_(k+1)[x]]
       = s_M(A(k,s_M(A(k+1,x))))
       = s_M(A(k,A(k+1,x)))
       = s_M(A(k+1,x+1)).

Hence every finite table entry exact. For height m≥0, the diagonal cap is r_m[s_M(m)]=s_M(A(m,m)) by the same truncation identity. If m≥M then r_m[M]=M; in this case a comparator can return true immediately since actual degree A(m,m)≥M+1. M=1 saturates even at m=0; M=0 comparator true but EarlyAccept excludes zero elapsed. No problematic zero-column accesses.

For a≥2, the R638 exponent-truncation identity s_M(a^{s_M(x)})=s_M(a^x) follows since for x≥M≥1 both full powers ≥2^M≥M. Define d_m=A(m,m), giving exact final Boolean

    Eq606(PowSat630(a,M,r_m[s_M(m)]),M)=1  iff  M≤a^{d_m}.

This standard correctness statement is mathematical. It is not a formal assertion in PV or PRA that all ordinary uncapped Ackermann values exist as internal numerals. No Ackermann value beyond actual M is ever constructed in the comparator.

## 2. Uniform actual polynomial-time cost

Take actual H numeric word of length m=|H| (every m has representatives, contents irrelevant), and actual U elapsed tally of length M=|U|. The abstract DP fills (m+1)(M+1) cells of width O(log(M+1)) bits by bounded addition or previous-row lookup. Even with ordinary sequential tape implementation and linear scans for lookups, complexity polynomial in m+M. Only two rows need be stored. Final PowSat630 uses O(log(M+1)) notation levels and arithmetic widths O(|a|+log(M+1)); hence polynomial in m+M+|a|.

It is essential to charge **actual U**, not the binary bit length of an arbitrary numeric M. If the comparator were passed M as binary with no elapsed tally or explicit certified row length, this DP would not establish FP. Our formed term takes U directly, so even false/malformed external τ cannot start a numeric τ-sized DP unless actual U has that length. The actual genuine successful counterreply already supplies a complete chronological first-halt trace of τ steps, so its tally length τ is at most polynomial in that supplied proof length. This is neither a full ordinary polynomial-clock certificate nor Ackermann expansion.

## 3. Genuine formed PV syntax

Generator [acksat646.py](../../experiments/ground_stage/acksat646.py) extends the actual R638 prior-only Def2.2 library and passes L604 full syntax formation; 23 new literal formation schemas. Packed row width b=M+1 bits per cell, M+1 cells, total L=(M+1)^2 bits. Let

    B(U)=smash(smash(U,3),smash(U,3)) = 2^((2M+1)^2).

Here 3=S(S(S(0))), actual base smash functions; |smash(U,3)|=2M+1. The exponent K=(2M+1)^2≥L, including M=0. All packed row values strictly below B. Previous E613 guards: Slice606(r,b i,b,B,B) is exact fixed-width field extraction for i≤M because (i+1)b≤L≤K and clock |B|≥K; PowRec606(b i,B,B) exactly 2^(b i) for i≤M. Values bounded by M fit b as M<2^(M+1). All row packing and arithmetic are exact on intended rows and cells.

Use actual recursions on notation length:

- AckBase646(U,Y) starts packed cell0=min(1,M), then at step i=|Yprefix|+1≤M appends min(M,i+1) at offset bi. When rec length exceeds M, do nothing. Evaluate at Y=U, giving complete r_0 packed row.
- AckNext646(U,r,Y) starts packed cell0=min(M,Read(r,min(1,M))). At step i≤M reads current previously written column i−1, caps that index by M, and reads r at exactly that index, caps result by M and appends result at offset bi. When i>M, do nothing. Evaluate at Y=U to obtain the next complete packed row.
- AckOuter646(U,H) starts AckBase646(U,U); each notation step uses AckNext646(U,previous,U). Bound B(U), hence complete row at level |H|.
- AckDiag646(H,U)=Read(AckOuter646(U,H),min(|H|,M)).
- AckClock646(a,H,U)=Eq606(PowSat630(a,M,AckDiag646(H,U)),M).

Every prepared append is syntactically Cap606(z+PowRec606(b i,B,B)*min(M,new),B); chosen if actual i≤M, else old z. Thus even for general bound variables outside intended row invariants, selected append result ≤B by L612, and unchanged result ≤B by recursive value-bound axiom. Each first-row and next-row base ≤M≤B. That last inequality follows e.g. M<2^(M+1)≤2^K=B with M+1≤K; basic binary length/smash estimates as E613. Could alternatively put an outer unconditional Cap around bases to make guard discharge syntactically immediate, but is unnecessary. Outer base and step ≤B by unconditional AckBase/AckNext value-bound axioms (same B). Both notation even and odd steps use the identical h symbol; these are exact guarded Def2.2 matrices and their chosen step guards discharge as described. Intermediate unselected append proposals are also capped; no assumption of short malformed indices needed to maintain formation bound. On intended rows, the old value is packed up to (i−1)st cell, so append adds at a disjoint offset, final packed value <2^L≤B; Cap doesn't clip. Induction on actual notation prefix gives complete row with each field in [0,M], previous table lookups exact, and no accidental high fields. This is a paper proof using prior formed helpers, not a machine proof of the entire comparator correctness theorem.

Actual packed evaluator costs polynomial in m+M+|a|, even though B's numeric value is large: |B|=K+1=O((M+1)^2); all products and helper clock lengths polynomial in M, each inner rec has M notation steps and outer m steps. The formed code computes all m levels, not needing optional early cutoff at m≥M. Exact source library and literal new schemas retained as acksat646_library.json and acksat646_schemas.json. Finite controls compare packed cells with vector DP and independently formulated recursively capped values (k≤3 also explicit closed forms): 21,450 cell comparisons, 6,500 final comparator comparisons, height1000 and cap289, height10000 at caps0 and1. No uncapped large Ackermann call. These controls check arithmetic and source formation only, not a machine proof of the independence claim.

## 4. Exact full search formulation and standard equivalence

Keep original marked native e, Good(y) containing genuinely verifying assignment for raw F, actual n(y), all 36 physical rows, hidden work origins, read-only input, unread append-only output. EarlyAccept(e,y,t,z) is precisely original complete chronological Trace_t and Succ_t with t≥1 and all earlier rows live; terminal row includes its actual append and verifies its own output assignment. It is a genuine FP checker in supplied data lengths when evaluated at actual elapsed length |U|. Invalid machine does not produce EarlyAccept. No output-equals-checking-witness constraint.

Use the exact new formed-language sentence

    Θ_ack := ∀e,H ∃y [
      Good(y) ∧ ∀τ,U,z
        ((len(U)=τ ∧ AckClock646(n(y)+2,H,U)=1)
                        → ¬EarlyAccept(e,y,len(U),z))].

Redundant ordinary binary τ can be omitted and U alone universally quantified. Either is fully and uniformly FP matrix with actual PV terms, because both comparator and chronology use length(U), not external numeric τ. H length supplies index m. As R630 comparator checks actual inequality via ordinary finite true mathematical meaning at exponent d_m, but no uncapped A or power witness is requested, even in positive proof. This is a distinct sentence from tower-indexed, ordinary-degree, padded-power, and fixed quadratic forms.

Standard equivalence Θ_ack iff P≠NP:
- If P≠NP, for each fixed e and H, d_m is one fixed finite integer. Success on every positive raw formula by a^{d_m} would give a polynomial SAT decision procedure by native clocked simulation and checking output, including dense relabeling for standard SAT. Hence some positive raw F has no actual verifying early success within this clock; choose a genuine satisfying assignment to form y. Exact comparator and genuine trace checker exclude all supplies τ,U,z. Invalid e gives no actual successes.
- If P=NP, search SAT by self-reduction and compile a genuine polynomial-time native algorithm with true verifying output on all positive raw inputs. Its runtime ≤(n+2)^D for one fixed integer D inclusive of constants. Since d_m=A(m,m)≥m+1 is unbounded, pick ordinary finite H with d_m≥D. Every Good y admits the true first-halt trace and actual elapsed tally, with comparator true. Thus Θ_ack false.

Cofinality here does not require the stronger theorem that d_m dominates primitive-recursive functions. The latter is for proof-directed native simulation cost only and independently audited. Each fixed H really specifies a single ordinary polynomial bound; no assumption of polynomial time in the degree value or its expanded representation. Exact honest early-time verification is what permits a succinct *cofinal family* while keeping a uniformly FP proof-checking matrix. No representability-growth artifact from missing enormous certificates.

The present report proves exact comparator, formation, and standard equivalence. It does not independently claim PRA proof extraction, PR runtime domination, IΣ₁/PA/ZFC independence, arbitrary equivalent formulas, original fixed quadratic nonproof, or old padded-power formulation. If the separate PRA universalization and PR dominance audits hold, the same exact self-code strategy can use H literal and actual native short replies; both comparator and complete trace checker cost at most polynomial in actual tally and record, so they add no non-PR cost or ordinary-degree expansion.
