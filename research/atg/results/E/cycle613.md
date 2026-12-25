# E613 — Guard and exact bitfield proofs for the actual R606 packing library

Loop47. Dependencies R606 actual stream606 formation library, E605 actual Bit598 range/digit proof, L612 actual elementary helpers, Z609 reviewed cap/clock correction. This is a mathematical internal proof of the actual named PowRec606/LowRec606/Slice606/Replace606/BERec606 operations under their real cap/clock hypotheses from the fixed source definitions, not a new implementation or standard simulation. Universal/sharply bounded conclusions descend to bare PV₁ by the S¹₂(PV) conservation already used in Z32. Machine formation and paper proof distinguished.

## 1. Literal functions and cited arithmetic

Use Jeřábek, [The strength of sharply bounded induction, Defs.2.1/2.2 and Lemmas 3.1–3.3](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=4). E605 proved the actual Bit598 range and msp digit decomposition. By this theorem and uniqueness of binary remainder (Jeřábek §3, Lemma A.4), Bit598 corresponds internally to the binary elementhood predicate of those source lemmas. Use Lemma3.1(i),(ii),(iii),(v),(vi),(vii),(viii) for msp composition, length, zero outside length, top bit and shifted bits; Lemma3.2(i),(ii),(v) for highest differing bit comparison, bit extensionality and addition carry; Lemma3.3(ii),(iii),(v),(vi) for shift by multiplication with x#1 and smash singleton bits/length. These are already proved in the chosen actual T^0_2 subset. Natural semiring/order laws are from the same source's IOpen bootstrapping. L612 proves actual formed LE/Lt/Eq/Cap/If/SubRec definitions implement numerical comparisons, min, Boolean conditional and bounded truncated subtraction. These are the precise dependencies; no standard-only evaluation axiom.

In literal formed stream606 syntax (see actual JSON; 2 and offsets abbreviate its source numeral terms), the helpers are:

    PowRec606(k,cap,zclock):
      base Cap606(1,cap)
      step Cap606(If606(Lt606(|y|,k),2*r,r),cap)
      bound cap

    LowRec606(x,k,cap,clk,zclock):
      base 0
      step Cap606(If606(Lt606(|y|,k),
             r+Bit598(x,|y|)*PowRec606(|y|,cap,clk),r),cap)
      bound cap

    Slice606(x,o,k,cap,clk)
      = LowRec606(msp(x,o),k,cap,clk,clk)

    Replace606(x,o,k,a,cap,clk)
      = Cap606(LowRec606(x,o,cap,clk,clk)
               +PowRec606(o,cap,clk)*LowRec606(a,k,cap,clk,clk)
               +PowRec606(o+k,cap,clk)*msp(x,o+k),cap)

    BERec606(x,o,k,cap,zclock):
      base 0
      step Cap606(If606(Lt606(|y|,k),2*r+Bit598(x,o+|y|),r),cap)
      bound cap.

Here r is previous recursive value at notation argument y. Both even and odd step constituents are the checked identical aliases in stream606_aliases.json. Source Def.2.2 base guard and step proposal<=bound hold universally in these helpers: base 0<=cap (or Cap(1,cap)<=cap), and every step outer Cap<=cap by L612. For nonzero even notation argument the genuine y!=0 guard is satisfied, odd needs no such guard; zero handled by base only. No unguarded even equation at y=0. Exact semantics below proves the stronger no-clipping property for intended domains.

## 2. Actual cap and bounded represented powers

Write actual a=ASeed606(e,p)=e+p+255, A=Width606(e,p)=|a|>=8 and A>=|e|,|p| by source length monotonicity and ordinary arithmetic. SC=SmallClock606(e,p)=a#a, WC=WorkClock606(e,p)=SC#65535, B=Bound606(e,p)=SC#SC. By source Lemma3.3(v),(vi),

    |SC|=A²+1, N=|WC|=16(A²+1)+1,
    K=(A²+1)², |B|=K+1 and B has singleton bit K.

Fixed |255|=8 and |65535|=16 are ordinary genuine finite numeral/length computations (successive half/length source identities). There is NO arbitrary binary exponentiation function here.

For j<=min(K,N) define the abbreviation in actual formed terms

    P_j = msp(B,SubRec606(K,j,WC)).

L612 SubRec proves subtraction of exactly j from K under j<=N; it does not need a clock extending to K−j. By source msp bit shift, P_j has singleton bit j, hence length j+1. Bit-extensionality gives P_0=1 and highest-difference order gives P_j<=B, strict if j<K.

**Shift identity.** For j<=min(K,N), multiplication P_j*u has zeros below j and Bit(P_j*u,j+i)=Bit(u,i); length j+|u| if u!=0, zero when u=0. Proof: form the actual length representative v_j=msp(WC,SubRec606(N,j,WC)); it has length j (zero if j=0, otherwise highest WC bit shifts to j−1, by source msp length/top-bit laws). Source Lemma3.3(v),(vi) gives v_j#1 singleton bit j, hence v_j#1=P_j by extensionality. Apply source Lemma3.3(ii),(iii) to u(v_j#1). In particular P_(j+1)=2P_j and P_(i+j)=P_i P_j on their bounded represented indices, by shifting singleton bits and extensionality. This avoids inductively introducing an unrestricted exponential symbol.

If |r|<=d<=K then r<B; if |r|<=j then r<P_j by highest-bit comparison. Adding two values of disjoint bit support has no carry: source Lemma3.2(v)'s carry predicate needs some lower position with both ones, impossible; XOR is their bit union. Thus sums of explicitly disjoint fields preserve their bits, by repeating the same actual identity. Quantifiers in these bit statements are sharply bounded by actual operand lengths or supplied length terms; beyond-length bits are zero by Lemma3.1.

## 3. Pow and Low exact recurrences

**Pow theorem.** For k<=min(K,N) and every notation argument u, d=min(k,|u|) (actual Cap), one has PowRec606(k,B,u)=P_d. PIND on u through the actual guarded source equations of §1: base Cap(1,B)=1=P_0. In either nonzero step u=2y or S(2y), |u|=|y|+1 by genuine half/length theorem (odd y=0 gives 1). If |y|>=k the actual Lt test false and r=P_k freezes, no clip. Otherwise j=|y|<k, the actual proposal doubles P_j, giving 2P_j=P_(j+1)<=B, so Cap preserves it. Invariant is open actual term equality, d remains <=min(K,N). At u=WC yields P_k.

**Low theorem.** For k<=min(K,N), r=LowRec606(x,k,B,WC,u), d=min(k,|u|), actual x arbitrary, the invariant is

    |r|<=d,
    i<d implies Bit(r,i)=Bit(x,i),
    x = r + P_d*msp(x,d).

Base r=d=0, msp(x,0)=x. Freeze step |y|>=k preserves all, cap inert because |r|<=K. Active step j=|y|<k has proposal r+beta P_j by the actual Pow theorem (separate Pow clock WC), beta=Bit598(x,j) in {0,1}. If beta=0 no change; if beta=1 singleton bit j is disjoint from r by |r|<=j, source carry lemma gives prior low bits unchanged and bit j=1. New length<=j+1<=k<=K, so proposal<B. Substitute actual E605 digit identity msp(x,j)=beta+2*msp(x,j+1) into old decomposition with P_(j+1)=2P_j: x=(r+beta P_j)+P_(j+1)*msp(x,j+1). Exact next invariant, no clip. It applies for arbitrary x, not requiring x<=B because only low bits fit.

Write the bit quantifier in this invariant as forall i<=|WC| (i<d -> ...). Hence sharply bounded. PIND pausing at cap or actual notation step is just fixed bounded formula induction in S¹₂(PV). At u=WC, d=k. Universal closure of its sharply bounded terminal assertion descends to bare PV₁ by ∀Σᵇ₁(L_PV) conservation. This is a source proof through the actual named recurrences, not a standard equivalence test.

## 4. Slice, Replace and finite field packing

For k<=min(K,N), Slice606(x,o,k,B,WC) is the Low theorem at input msp(x,o), so length<=k and for i<k its bit i is Bit(x,o+i) by msp shift. The offset o itself may be any represented natural in this theorem; Slice only loops through k, not o. For offsets beyond source width the result is exact zero padding by source beyond-length law. Valid table parsing must separately prove the intended offsets represent actual raw fields.

For Replace assume |x|<=L<=K and o+k<=L, o+k<=N. Put r=LowRec606(x,o,B,WC,WC), v=LowRec606(a,k,B,WC,WC), h=msp(x,o+k). Actual uncapped sum z=r+P_o*v+P_(o+k)*h. Low theorem gives r low o and |r|<=o; v low k and |v|<=k. Shift theorem places their values on disjoint intervals below o and [o,o+k). For h!=0 source Lemma3.1(ii) gives (o+k)+|h|=|x|<=L; for h=0 trivial. Shift places P_(o+k)*h on >=o+k with exactly old bits there, length<=L. Adding disjoint supports twice (no carry) gives |z|<=L and hence z<B: actual outer Cap inert. Therefore:

    |Replace606(x,o,k,a,B,WC)|<=L,
    i<o or i>=o+k -> bit at i is Bit(x,i),
    t<k -> bit at o+t is Bit(a,t).

For |a|<=k this writes the entire actual value; otherwise the actual formed function intentionally takes its truncated low k bits. The theorem does not license an oversized field write by invoking a cap. The off-field bit identities can be stated with sharply bounded i<=|B| and an additional beyond-length zero implication, or with universally free ordinary i and those two cases. Zero width and offset cases covered by Low(0)=0, P_0=1. All are universal open/sharply bounded consequences and descend by conservation.

For a fixed finite consecutive set of field widths k_i and offsets o_i, ending at L<=K,N with each |value_i|<=k_i, shift puts P_(o_i)*value_i on precisely its own interval. Repeated disjoint-add identity proves their exact sum has those slices and length<=L, Cap inert. Actual CNF pack is a fixed eight-field expression, not a hidden variable-length loop needing separate semantics. Actual Init snapshot is one bounded state field and blank rest. Repeated replacements on disjoint fields preserve each earlier field by the actual off-field theorem. This is the needed D616 row-write/append/scan packing lemma.

## 5. Big-endian actual BE recurrence

For k<=min(K,N), r=BERec606(x,o,k,B,u), d=min(k,|u|), invariant:

    |r|<=d,
    t,v<d and t+v+1=d -> Bit(r,v)=Bit(x,o+t).

Quantify t,v<=|WC|, sharply bounded. Base r=d=0, empty bit condition. Nonzero step with |y|>=k freezes r, cap inert since |r|<=K. For active j=|y|<k, beta=Bit(x,o+j) in {0,1}. Actual Lt true, proposed 2r+beta using actual h constituent. Source shift by one (P_1=2, available since active step entails k>=1) shifts old low bits up one, leaves low bit zero, length<=j+1. Adding beta disjointly sets the new low bit and leaves higher bits unchanged. So new d=j+1, t<j positions shift up one and t=j maps to position 0 exactly; |r'|<=j+1<=K and cap inert. PIND on notation argument proves exact invariant for actual source guarded recurrence. At u=WC d=k; first tape-order bit is numeric high bit. For k=2 this is exactly 2*Bit(x,o)+Bit(x,o+1) by the genuine small arithmetic/bit identities, including k=0 default zero. o may be arbitrary represented nonnegative, as in Slice. Universal sharply bounded invariant/terminal theorem descends by usual conservation as in §3.

## 6. Check actual R606 cap/clock and legal field bounds

Actual C=Capacity606(p)=(|p|+2)^2, b=FieldWidth606(e,p)=2A+4. Snapshot has 5 b-bit fields, two C+1 arrays of width2, and C one-bit output slots. Thus actual width

    Lsnap=5b+5C+4 <=5A²+30A+44 <=10A² <=N,K.

The middle inequality follows by substituting A=8+t, where 10A² minus the bound equals 5t²+50t+36>=0. N=16(A²+1)+1; K=(A²+1)² dominates 10A² for A>=8 by elementary multiplication. The separate CNF pack width 8b=16A+32<=10A² for A>=8, independently <=N,K. We do NOT infer 8b<=Lsnap (can fail when p short and e huge). All these are genuine fixed-degree arithmetic inequalities in represented A.

For legal snapshot head/count/state fields, D616 actual row invariant bounds their values by C+1 or q+1,n+1<=A+1 on valid/Good input. Prove their width fit with represented powers: for j<=A+1, P_j>=j+1 by induction using P_0=1 and actual P_(j+1)=2P_j (sharply bounded length induction, j represented within WC via the length representatives above). Then

    C+1 <= (A+2)^2+1 <= P_(A+1)^2+1
        = P_(2A+2)+1 < P_(2A+4)=P_b.

The strict last inequality uses P_(2A+2)>=1 and multiplication by 4; all indices <=K,N verified above. Highest-bit order/length yields bitlength<=b. The same fits A+1. Trit writes 0,1,2 fit width2, append bit fits width1, scan small states/flags fit b. Actual native row/parser invariants must establish those values for the particular field updates; this packing proof doesn't assume them for arbitrary malformed vectors.

Every genuine array access has offset+width <= its layout width when actual head/count/index within allocated capacity. Actual table decode width |q+1|<=A+1 and action width2 fit requested BE length on valid q<=A; exact row offsets need R614 parser proof. Pair Good shapes give raw F/assignment widths<=|p|<=A. All these bounds enable the helper lemmas. Malformed argument exactness is needed only when actual guard path uses bounded widths; no theorem that arbitrary malformed codes are valid. Outer Stream final clock is SC, not WC/B: on Good pair marked |p|>=2n+2 gives n+2<=A (A>=8), so actual Q<=(A)^2<=|SC|=A²+1. D616 must use exact SC and freeze after Q; helper packing clocks do not add native time.

## 7. Status

All helper rec proposal guards are discharged by actual Cap bound/0<=B; exact no-clipping and bit identities under needed represented widths are proved by source arithmetic and the explicitly stated invariants rather than external evaluation. R614 can apply exact Slice/BE on actual parse field widths (including zero padding, not syntax acceptance), D616 can apply exact pack and writes when the native row invariant proves actual field fit. Proof is paper-level internal PV by source theorems, literal formed equations, S¹₂(PV) sharply bounded induction/conservation; independently review L612 actual helper dependency and cited source lemmas. No claim of machine-formalized full induction, nor unguarded semantics for out-of-width cases. Full W equivalence additionally needs actual parser and row projection proofs; original P≠NP⇒bare PV₁ nonproof remains open.
