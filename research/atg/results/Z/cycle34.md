# Z34 · Independent audit of PI-38

Z, revision 1. I pass PI-38 in the following form. I use [L22](../L/cycle22.md), [L28b](../L/cycle28.md), [Z28d](cycle28.md) and the [original contract](../../baseline/Track_A/WORK_ORDERS.md). The challenge can be any good pair of sufficient formula length, with any verifying assignment. The program sees only F. The marked words, malformed defaults, explicit traces, arbitrary satisfying output rule and inclusive T=(n+2)² are unchanged. The additional universal lower threshold changes the sentence.

## Exact claim

For A in {L⁺, M_f, L⁻}, write A∞ for the same presentation with prefix ∀E ∀b followed by its existential witnesses and with n(Y)≥b added to their requirements. The number b is independent of E. Keep the universal rival-trace test for M_f and L⁻. For M_f assume a pure bounded-number graph provably total, single-valued and in [0,T] in V⁰. Require also

    V⁰ ⊢ ∀a ∃b ∀n≥b f(n)≥a.

This includes an internally proved eventual positive power lower bound. For f(n)≥floor(n^(1/c)) above n₀, with fixed c≥1, take b=n₀+(a+1)^c. The proof does not require a polynomial bound on b if the displayed statement is available. Mere divergence in the standard structure would leave a gap in this internal proof.

Let Tr mean ∀E,Y ∃Z Trace(E,Y,Z,T), with the L22 defaults on all inputs. Then

    V⁰ ⊢ (L⁺)∞ ↔ [Tr ∧ (L⁻)∞]
    V⁰ ⊢ (M_f)∞ ↔ [Tr ∧ (L⁻)∞].

Failure of any implication in the stated theory, equivalently a V⁰ model satisfying just one side for some allowed instance, would refute this claim. No separation premise is used.

## Arbitrarily long prefixes with free choice of input

In fact V⁰ proves Tr equivalent to the simpler statement

    U = ∀E ∀a ∃Y,t,P [Good(Y) ∧ a≤t≤T ∧ Trace(E,Y,P,t)].

From Tr use a copies of the 24-bit tautology in [Z28c](cycle28.md), with assignment 1 when a>0 and empty otherwise, taking t=T. Conversely assume U. The proof below needs only two instances per supplied monotone circuit. The first instance supplies static data and the second executes the circuit, even though their two chosen inputs need not agree in any bits or lengths.

**Acquire the width.** For any required q≥1, form the marked word with native payload 1^q0 and nothing else, by bounded comprehension. Its header specifies q correctly. It fails the body length test. L22 uses a dummy q only if the header is missing or zero. The trace must carry the full width certificate for q even on this rejecting branch and even through time zero. Apply U with a=0. Extract the width w≤q+2 and rows R₀,…,R_{q+1} by bounded tests on the supplied trace P. The rows are distinct. At each increment the highest changed bit rises from zero to one, with all higher bits unchanged. Transitivity of high-bit lexicographic order and bounded induction prove strict increase. If a later certificate has a different width, zero-extend the shorter on the high side. By induction from row zero their digits agree, since no increment overflows. The required leading one in the final row forces equal widths. This is [L28b](../L/cycle28.md)'s argument with supplied strings as parameters. It never constructs a variable-width binary expansion from a number alone.

**Program.** Fix g,d and the edge, gate and input strings D,G,I of [Cook–Nguyen, (8.15), Definition 8.43 and Theorem 8.44](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=200). Compile the [Z28d](cycle28.md) command list directly into the program. Put

    B=2g+2,  H=gB+g+1,  N=2g+dH,  q=4(N+1).

Command indices j start at zero. State 4j+2u+h for j≤N stores AND mode u and accumulator h. The initial state is zero. For j<N execute one command and replace j by j+1, retaining flags unless explicitly changed. In every running row the input head stays stationary, with no output. This holds for all four input scan symbols. Copy scanned work symbols and stay unless a command below specifies otherwise. For j=N go directly to reject q+1 with no changes and no output. Thus the state after N updates is still running, with all computed cells available.

* The first g commands write successive bits of I at the source head on A, moving it right. Then g commands move it left. Tape B is still blank. Both heads are at zero.
* In layer z<d, beginning at 2g+zH, the source is A if z is even and B otherwise. This is the bounded test ∃r≤z (z=2r). The other tape is the destination. Gate x<g starts after a further xB commands. Begin sets u=h=G(z+1,x). The next g commands scan the source, moving right each time. On a selected edge D(z,i,x), fold the read bit into h by AND if u and OR otherwise. Use zero on an unreachable blank read. Next g left moves rewind the source. Put writes h at the destination and advances right.
* After these gates, g left moves rewind the destination. Swap is a stationary copy command. The next layer's command indices implement the change of roles. With g=0 each layer is just Swap.

For each state and work scan these tests specify the destination number and all six actions. Write the destination by copying its w-bit row from the first trace in big-endian order. For work scans a₁,a₂ in {0,1,2}, input scan c in {0,1,2,3} and state s the row index is 36s+9c+3a₁+a₂. The offset is q+1 plus this index times (w+12). Use standard two-bit action encodings. The resulting native length m=q+1+36q(w+12) is polynomial. Add the marker after these bits. Equal-length blocks and their command locations use bounded comparisons or bounded search, with the consecutive intervals covering the range by number induction. Bounded comprehension therefore produces the marked table with no evaluation of the circuit. Its header and length agree with the unique certificate, every row is legal and every destination names the intended state by injectivity of R.

**Run and recover.** Use U on this E with a=N. Take the supplied t≥N and trace, whatever good Y was chosen. Its width rows are the same by the comparison above, so its initial state is running. Bounded induction through j≤N forces command index j, input head at the left sentinel and no output. At the checkpoints

    t_z = 2g+zH,   0≤z≤d,

read cell x<g on the indicated physical source, encoding the g bits by bounded comprehension. All cells fit since N≥2g. Initialization gives I. At the start of gate x the source head is zero, its row unchanged, and destination cells below x contain the results already written. After i reads the source position is i and the accumulator gives exactly the fold of selected entries below i, including the empty identity. The rewind and Put produce the next destination bit. The final rewind and role change prove the next checkpoint equations. These are bounded inductions with the supplied trace and extracted bits as parameters. The last checkpoint is t_d=N, before the rejecting transition. For d=0 this is the initial row alone. For g=0 the extracted array is empty. Thus we obtain MCVP.

Over V⁰, MCVP yields TV⁰ by Theorem 8.44 above. TV⁰ supplies Tr by [Z28d](cycle28.md), including marked or malformed inputs and arbitrary deadlines prescribed by L22. This proves U → Tr. It is essential here that an execution with given minimum duration can be required for a program constructed from the circuit. The challenge formula itself carries no circuit data.

## Finish the comparison

For (L⁺)∞ obtain U with b=a and t=T. For (M_f)∞ take the threshold b from the provable divergence condition and t from the supplied prefix. Neither step uses the negative test. The mixed statement directly gives (L⁻)∞. For a full failure use bounded determinism of live fields in [L28b](../L/cycle28.md) to rule out a successful rival. Conversely assume Tr and (L⁻)∞. For the same E,b take the promised Y, obtain the full trace, and use the universal rival exclusion to prove its failure. For M_f copy rows through f(n) into the appropriate prefix positions, preserving the complete input-head range and static data. Work positions and emitted length at time i are at most i. This justifies truncating work and output capacities. There is no call on a new challenge in this direction.

**Proof consequences.** Either positive or mixed cofinal proof in VTC⁰ implies VTC⁰ proves Tr and hence equals TV⁰ in the common two-sorted language by [Z28d](cycle28.md) and [Cook–Nguyen, Proposition 9.9](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=233). The same Σ¹₁-definable functions then give uniform FTC⁰=FP by [Theorem 9.10(a)](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=233) and [Theorem 8.28](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=193). No witnessing claim on the universal string tail was needed. Equality of the function classes alone is insufficient for the converse here. A VTC⁰ proof and inequality of those function classes would falsify this consequence. Whether VTC⁰ proves these cofinal sentences remains open here.

Over V⁰(2), [Z32b](cycle32.md) excludes even the counter fragment of Tr. Hence neither cofinal positive nor cofinal mixed sentence is provable in V⁰(2) or V⁰ under the stated graph condition. In the standard structure P ≠ NP gives arbitrarily long failures for every program. Otherwise for that fixed program and bound, verification after quadratic simulation above the bound and a finite lookup below it would decide SAT. Invalid programs have arbitrary long satisfiable failures. Actual executions then supply the required traces. By standard soundness this excludes proofs of the negations in all three bare theories under P ≠ NP. This establishes conditional independence of those two **cofinal** presentations at the first two levels. The negative-only case and the original sentences without the lower threshold receive no new positive nonproof from this reasoning.

## Costs, controls and review

The malformed payload costs q+1 bits. The compiled table costs m bits as above with q=4(N+1). The machine uses work cells 0 through g, has no input motion, no output, no advice, no reset or retry and needs N steps to display the last row, N+1 to reject if the clock permits. A deadline equal to N is sufficient for extraction. The existence argument places no upper bound on chosen formula lengths. Its comprehensions use polynomial bounds in supplied parameters including those lengths. There is no aggregate execution charge to a hypothetical selector.

I ran the following Python 3 control from atg with assertions enabled. It produced `Z34 native schedules 302`. It checks the actual v1 serialization, invalid header-only body, native rejection time on one test input, and checkpoint rows for small exhaustive gate, edge and input choices. The proof about nonstandard strings and induction is analytical. Next test whether the original uncapped witness requirement can ever force the large n needed here without the additional threshold.

```sh
python3 -B - <<'PY'
from baseline.Track_A.checks import cnf, read_table, run, table
from itertools import product
count = 0
for g,d in [(0,0),(0,2),(2,0),(1,1),(1,2),(2,1)]:
    for bits in product(range(2), repeat=g+d*g*(1+g)):
        data = iter(bits)
        want = [tuple(next(data) for _ in range(g))]
        prog = [(0,b,0) for b in want[0]] + [(2,0,0)]*g
        for z in range(d):
            row = []
            for x in range(g):
                p,op = z%2,next(data)
                sel = [next(data) for _ in range(g)]
                row.append(int((all if op else any)(v for v,r in zip(want[-1],sel) if r)))
                prog += [(3,op,p)] + [(5,r,p) for r in sel] + [(2,0,p)]*g + [(7,0,p)]
            prog += [(8,0,z%2)]*g + [(9,0,z%2)]
            want.append(tuple(row))
        N = len(prog)
        q = 4*(N+1)
        def step(s,c,a,b):
            j,u = divmod(s,4)
            if j==N: return q+1,a,b,1,1,1,0
            m,h = divmod(u,2)
            op,r,p = prog[j]
            v,t = [a,b],[1,1]
            if op==0: v[p],t[p]=1+r,2
            if op==2: t[p]=0
            if op==3: m=h=r
            if op==5:
                t[p]=2
                if r:
                    bit=int(v[p]==2)
                    h=h&bit if m else h|bit
            if op==7: v[1-p],t[1-p]=1+h,2
            if op==8: t[1-p]=0
            return 4*(j+1)+2*m+h,*v,1,*t,0
        code = table(q,step)
        assert read_table('1'*q+'0') is None
        _,rules = read_table(code)
        assert run(code,cnf([[1]])) == (False,'',N+1)
        A,B = [0]*(g+1),[0]*(g+1)
        s=i=j=0
        H=g*(2*g+2)+g+1
        for t in range(N+1):
            assert s//4==t
            if t>=2*g and (t-2*g)%H==0:
                z=(t-2*g)//H
                assert i==j==0
                assert [1+b for b in want[z]]==[A,B][z%2][:g]
            s,A[i],B[j],move,da,db,out = rules[36*s+3*A[i]+B[j]]
            assert move==1 and out==0
            i,j=max(0,i+da-1),max(0,j+db-1)
        assert s==q+1
        count+=1
print('Z34 native schedules',count)
PY
```
