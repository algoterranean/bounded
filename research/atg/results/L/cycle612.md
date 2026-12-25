# L612 — Actual elementary stream606 helper guard proofs in bare PV₁

Dependencies L596/L604/E605/Z609/R606. This is a paper derivation for the exact formed declarations in `experiments/ground_stage/stream606_library.json`, not a new independently named arithmetic function and not a machine proof of all PV theorems. In fact no S¹₂(PV) conservation is needed for this batch: every induction below has a quantifier-free matrix, hence is directly an instance of the **open PIND** axiom of the chosen actual PV₁ presentation.

## 1. Source, abbreviations and arithmetic support

Use Jeřábek, [The strength of sharply bounded induction (2006), Defs.2.1–2.2, pp.2–3](https://users.math.cas.cz/~jerabek/papers/t02.pdf#page=2), §3, Lemma 3.1(i)–(viii), and Appendix Lemmas A.3–A.4, pp.14–15. The source includes T⁰₂ arithmetic and its bootstrapped IOpen elementary axioms (addition/multiplication commutative ordered nonnegative semiring, cancellation, discrete total order, no successor equals zero, successor injectivity, multiplication/addition monotonicity, division-with-remainder uniqueness). J06 Lemma3.1(iii) says j≥|x| implies msp(x,j)=0, (viii) says x≤y implies |x|≤|y|; Def2.1 has |0|=0, x≠0⇒|x|=S|msp(x,1)| and msp(x,0)=x. E605's independently replayed genuine theorem gives, for all x,j, actual Bit598(x,j) in {0,1} and msp(x,j)=2msp(x,Sj)+Bit598(x,j).

Notation 0,1,2 are actual S numerals; multiplication/addition/≤ and |·| are the actual source functions/relation. Write h(t)=msp(t,1). All strict inequalities abbreviate source ≤ plus disequality, not Lt606 until derived. For t≠0, E605 with j=0 decomposes t=2h(t)+b with b in {0,1}; division uniqueness gives h(2y)=y and h(S(2y))=y. In particular in the even nonzero case y≠0. In both nonzero cases |t|=S|y|. These facts allow applying the exact guarded even/odd defining clauses to t after induction on h(t). The only form of induction used is φ(0) and ∀t(φ(h(t))→φ(t)) ⇒ ∀tφ(t), with other function arguments free parameters and actual open formula φ. No induction on an externally standard clock.

The actual rec declarations have prior constituent IDs as follows:

| rec | g | h0 | h1 | b |
|---|---|---|---|---|
| ZeroRec606 | ZeroRec606G | H0604 | H0604 | B604 |
| LErec606 | B604 | LErec606H0 | LErec606H0 | H1604 |
| PredRec606 | G604 | PredRec606H0 | PredRec606H1 | PredRec606B |
| SubRec606 | SubRec606G | SubRec606H0 | SubRec606H0 | SubRec606B |

These IDs are read directly from the final 119-declaration library and alias map. Unfold containing term definitions using their genuine composition equations. Each step below first proves the corresponding source bound/guard, then uses the actual guarded equation; universal bound axioms are never mistaken for operational equality.

## 2. Zero test and Boolean selector

ZeroRec606(d,t) has base1, both step bodies0, bound1 for all arguments. The source order laws give 1≤1 and 0≤1, so every base/odd/even-nonzero guard holds; apply parity above. No induction is needed. Its composition Not606(x)=ZeroRec606(0,x) therefore equals1 if x=0 and0 if x≠0. Its result is always Boolean, and Not606(Not606(x)) is1 precisely when x≠0.

If606(c,a,b)=c·a+Not606(c)·b. For **c in {0,1}** (only), source identities give If606(1,a,b)=a and If606(0,a,b)=b. Hence when both selectable outcomes are Boolean the result is Boolean. No unquantified assertion that arbitrary non-Boolean c acts as a selector is needed. Multiplication of Boolean operands is conjunction; Or606(a,b)=Not606(Not606(a)·Not606(b)) is Boolean disjunction for Boolean a,b. Truth tables follow by the four finite cases and 0≠1 (E605 source proof).

## 3. Comparator correctness with a completely open invariant

Fix x,k. Put z=LErec606(x,k,t), j=|t|, X_j=msp(x,j), K_j=msp(k,j). The actual base is1, both step bodies are

    If606(Bit598(x,j), If606(Bit598(k,j),z,0),
                          If606(Bit598(k,j),1,z)),

with j the **parent's** length, and bound1. Prove by open PIND on t the conjunction

    z=0 OR z=1,
    x≤k  ↔  (X_j<K_j OR (X_j=K_j AND z=1)).       (LE-I)

At t=0, the guarded base holds, z=1, X_0=x and K_0=k. Source total order gives LE-I. For t≠0 use predecessor y=h(t) with length j, prior z and Bit598 digits a=Bit598(x,j), b=Bit598(k,j). By the proved Boolean selector and the prior Boolean conjunct, the literal step term h is 0 or1, hence ≤1. In the even branch y≠0. Thus the defining equation for actual LErec606 at t gives h. More explicitly h=z if a=b, h=0 if (a,b)=(1,0), h=1 if (a,b)=(0,1).

Write U=X_{j+1}, V=K_{j+1}. E605 gives X_j=2U+a, K_j=2V+b. If U<V then 2U+1<2V (discrete order, multiplication monotonicity; also explicitly used in J06 Lemma3.1(iv)), so X_j<K_j regardless of a,b. If U>V then X_j>K_j. If U=V then a<b gives X_j<K_j, a>b gives X_j>K_j, and a=b gives X_j=K_j. Substitute these cases in the induction hypothesis, obtaining exactly x≤k iff U<V or U=V and h=1. Also |t|=j+1. This proves LE-I, including guard validity for every actual t, all models. No exponentiation/packing or truncated difference used, so the later helper proof dependencies are acyclic.

The actual LE606(x,k) composes the rec at t=S(add(x,k)). By semiring identities x≤x+k and k≤x+k and x+k≤S(x+k), then J06 3.1(viii), j≥max(|x|,|k|). By 3.1(iii), X_j=K_j=0. LE-I gives the exact universal open theorem

    LE606(x,k) in {0,1} AND (LE606(x,k)=1 ↔ x≤k).

By total order and antisymmetry, the exact compositions Eq606(x,k)=LE606(x,k)·LE606(k,x), Lt606(x,k)=Not606(LE606(k,x)) are Boolean and have value1 iff x=k and x<k, respectively. Cap606(x,b)=If606(LE606(x,b),x,b) is exactly min(x,b) (two open branch equations, not an added min axiom): x≤b⇒Cap=x; b<x⇒Cap=b. In particular Cap≤b AND Cap≤x, universally. These are genuine PV theorems derived in the actual library, not claims of extensional comparison in standard ℕ.

## 4. Actual saturating predecessor

PredRec606(d,t) has base0, bound t, even step S(2z), odd step 2y with previous z=PredRec606(d,y), d dummy. Apply open PIND to

    z≤t AND (t=0→z=0) AND (t≠0→S(z)=t),

where z now denotes result at current t. At 0 base guard 0≤0. At t=2y nonzero use y≠0 and prior S(z)=y. Source ring arithmetic gives S(S(2z))=2S(z)=2y=t. Consequently step S(2z)<t, so even guard is satisfied and that actual result has successor t. At t=S(2y), step 2y<t and successor t directly, so odd guard satisfied including y=0. The source bound axiom and actual result equality justify the bound conjunct; no arbitrary subtraction used. Thus the composed Pred606(x)=PredRec606(0,x) satisfies Pred≤x, Pred(0)=0, and x≠0⇒S(Pred(x))=x. This yields saturating decrement and its exact positive-case inverse of successor, by injectivity. All functions are total including x=0.

## 5. Actual truncated subtraction with explicit clock dependence

SubRec606(x,k,t) has base x, bound x, identical even/odd step h=If606(Lt606(|y|,k),Pred606(z),z) with parent y and its result z. The guard always holds: prior z≤x by the source bound axiom, Pred606(z)≤z, and actual Lt/If give either z or Pred(z). Base guard x≤x. In particular every **actual** Def2.2 recurrence equation now applies, even on arbitrary insufficient clocks.

Let j=|t|, m=Cap606(k,j) (actual proved min), z=SubRec606(x,k,t). The exact open PIND invariant is

    z≤x AND (m≤x→z+m=x) AND (x<m→z=0).          (SUB-I)

Base j=0, m=0 by Cap correctness, z=x. For t≠0 let y=h(t), j=|y|, z old result, m old minimum, m'=Cap606(k,Sj). If k≤j, m'=m=k and actual Lt false, hence h=z and the invariant persists. If j<k, m=j, m'=Sj. Three exhaustive cases in source discrete order:
- j<x. Prior z+j=x implies z≠0 (otherwise x=j); by predecessor theorem S(Pred(z))=z. Hence Pred(z)+Sj=z+j=x, m'≤x and SUB-I at new t follows.
- j=x. Prior z+x=x and cancellation give z=0, then h=Pred(0)=0. Here m'>x.
- x<j. Prior z=0, h=0 and m'>x.

In all cases h≤x already proved by guard. Thus SUB-I, for arbitrary numeric k and t, is an exact total theorem. For |t|≥k, m=k and this says the intended truncated difference (x≥k⇒z+k=x, otherwise z=0). For shorter t it is exactly truncation by min(k,|t|), not silently full subtraction. In R606 the helper named Sub is this very rec, not a separate symbol; its callers discharge |WC|≥k using the explicit position bounds. Mathematical notation x−k clipped at0 may now be used as shorthand for these equations under the stated clock condition.

## 6. Consequence and scope

Every invariant above is a finite propositional combination of equations/inequalities between actual PV terms, with induction variable t and free parameters. Def2.2 open PIND directly licenses it; the T⁰₂ arithmetic lemmas cited are actual theorems of the included base, not standalone axioms asserted by a truth oracle. Thus the displayed universal open results are genuine bare PV₁ theorems in the fixed formed library. This is stronger than merely concluding that the helper algorithms compute the correct functions in standard numbers or asserting conditional guards. Independent mathematical review, not a machine replayed general PV proof object, is requested; the machine-checked E605 Bit theorem remains as separately recorded. They may support downstream formed packing, parser and stream guard proofs without appealing to a generic function semantics assumption. Actual full W_short↔W_run integration and universal native function correctness have not been derived here; nor does this report address cofinal rank/SAT under P≠NP or prove the original endpoint.
