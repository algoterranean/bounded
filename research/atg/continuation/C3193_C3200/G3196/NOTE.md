# G3196 — uniform all-paid-odd-prime full IPS and tight pc detector

**Result.** For variable odd prime p paid unary and p≤n, actual Fp tensor n³ with rank budget k=n+c, supplied invertible Fp third-slice combo A and combo B, construct an actual polynomial-size original full IPS whenever rank_Fp((A^-1 B)^p−A^-1 B)>pc. Uniform fixed polynomial exponent in p,n,k, no fixed-prime or fixed-defect exponent, no exponential branch/pivot search or hidden PIT. This improves G3188 threshold (2p−1)c, itself now implemented uniformly in p; same separate native codec, both APIs preserved. Supports ROOT3199 uniform odd-prime full/sparse separation on its independently established actual rank family, including growing c and physically paid p in model cut. No claim conventional P vs NP independence, arbitrary tensor proof completeness, BRCP/PaidEscape/unary D/public push.

## 1. Uniform general-p older detector compiler

primeips3196.compile_ips implements G3188 general formula for detector rank>(2p−1)c. Let U,V factor arrays; D=diag(t_l), E=diag(z_l) actual third coefficient combos; Ã=UDV,B̃=UEV, δ=det Ã,W=V adj(Ã)U; R=W/δ in fraction field and Q=I−DR, Q'=I−RD rank c. G3188 proves R*=R+R(D^p−D)R differs from D^{p−2} rank≤2c, telescope and field-lane correction gives (2p−1)c. With N0=2(p−1), m=(p−2)(p−1), S=δW+W Z_D W, K(D)=Σ_{j=0}^{p−4}D^{p−2+j(p−1)} (empty p3), actual cleared corrected polynomial matrix is

    J=U[E(S E)^{p−1}−δ^{N0}E−δ^{N0}Z_E D^m
        −δ^{N0}E K(D) Z_D−δ^{N0−1} E W Z_D]V.

Shifted A',B' from actual original residuals use numerator δ'^{p−1} B'(adj A' B')^{p−1}−δ'^{N0} B', chosen actual nonzero minor and scale its inverse. δ'^{N0}=1 over actual nonzero Fp. At zero Y,Z both determinants identical; at actual residuals corrected minor zero formal, shifted scaled minor1. Native generic p3 and p5 incl defect-one p5 n10 checked. Older API behavior preserved.

## 2. Tight pc via rectangular displacement

Work for proof over fraction field Fp(X), δ≠0 formal since nonzero A combo lets first n symbolic terms specialize to identity, other factors zero. Define C=Ã^-1 B̃, F=D V, L=D^{p−2} E and Q=I−D R. DR rank-n idempotent, Q rank c as G3180. Exact rectangular displacement:

    G=F C−L F=(DR−D^{p−1}) E V
     =−D^{p−1} Q E V−(D^p−D) R E V.

Identity by multiplying out DR−D^{p−1}=−D^{p−1}(I−DR)+(D−D^p)R. Actual field-error diagonal Z_D (D^p−D), so corrected G*=G+Z_D R E V=−D^{p−1}Q E V rank≤c. Noncommutative telescoping:

    F(C^p−C)=(L^p−L)F+Σ_{j=0}^{p−1}L^j G C^{p−1−j}−G.

Combine j=0 term and −G as G(C^{p−1}−I), precisely p terms not p+1. D,E commute diagonal; with

    Kt(D)=Σ_{j=0}^{p−3} D^{p−3+j(p−1)},
    ZL=D^{p(p−2)} Z_E+E Kt(D) Z_D,

L^p−L=ZL at actual field error placeholders by power telescoping (D^{a+p−1}−D^a=D^{a−1}(D^p−D), a≥1). Actual third combos in Fp have t^p−t equal same linear combo of original field errors by Frobenius, likewise z. Multiplying by U (UF=Ã) yields corrected rational matrix

    J_rat=Ã(C^p−C)−U ZL F
        +U[Σ L^j Z_D R E V C^{p−1−j}− Z_D R E V]
         =U[Σ L^j G* C^{p−1−j}−G*],

rank≤pc (rank each factored displacement≤c). Clear δ^p, all exponents nonnegative, Cnum=adj(Ã) B̃:

    H0=δ B̃ Cnum^{p−1}−δ^p B̃,
    J=H0−δ^p U ZL F
       +U Σ_{j=0}^{p−1} δ^j L^j Z_D W E V Cnum^{p−1−j}
       −δ^{p−1} U Z_D W E V.

At Z=0 J=H0. At actual errors J rank≤pc in fraction field, any r=pc+1 minor identically polynomial zero. Shift A',B' with exact original coordinate residual placeholder combinations (Y=T−CP); actual A',B' are given actual matrices. At actual Y shifted H0=δ A(C_actual^p−C_actual) since δ^p=δ over Fp. Deterministic select nonzero actual r×r minor, scale inverse of its determinant in Fp. C_IPS=scale*(det minor shifted H0−det minor corrected J). At zero Y,Z identical determinant subtraction zero; at actual residuals scaled shift1 and corrected0 formal. No symbolic inverse or division in actual circuit, only fixed ground scalar and external fraction-field proof. This detector works for arbitrary paid c and p; not a necessary condition on negative rank. Native tested genuine cases beyond older detector; no claim universal proof of Kruskal uniqueness.

tight3196.compile_tight implements above with original shifted slices, powers and correction, actual rank detector; determinant scale computed from δ times actual H including nonidentity A det2 control. Parent's p2 formula also works abstractly with L=E,ZL=Z_E,Kt empty, but actual generic odd grammar p≥3 (no native p2 compatibility asserted). Lean proves exact ring displacement, noncommutative power telescoping step, general power-factor identity and combining first term; formal rank sum, fraction-field embedding and generation external.

## 3. Actual uniform paid prime codec and complexity

primefield3196.py separate generalized packet, not bitwise old F3 G3188. Original Fp equations coordinate T−CP and field X^p−X; physical T dense ceil(log2 p)-bit digits per value, final true marker; unary marked Pwire and Kwire (p or k ones plus final true), n positive, exact T length; p prime and p≤n guard before trial division O(√p) arithmetic, so p physically paid. Slice vectors same marked p digits. Numeric helpers assume already paid shape,k,p. Actual proof packet gamma p, gamma gate count, op and args gamma (0 constant digit,1 input,2 add,3 multiply), constant<p, input<2nv+N, arithmetic refs strictly earlier, subtraction multiply by p−1. Last gate output. Gamma field degree m, exact p-digit monic irreducible polynomial m+1 entries, final marker. Decode checks range/count/cursor before enumeration. Degree recurrence actual gate syntax; field p^m>8 max(1,p*syntactic degree) guarantees formal identities from all extension-point evaluations (degree after substitutions ≤p times). Actual deterministic irreducibility Rabin using modular Frobenius powers and gcd per prime divisor of m; factoring m trial division polynomial in physically paid m. No exponential enumeration in verifier, no hidden PIT. Point word each coordinate m field digits, exact final marker, evaluator computes both identities over stored field. Accepted certificate syntax+all legitimate point tests (not deterministic formal verifier).

Both compilers actual division-free Berkowitz characteristic polynomial, odd sign-correct determinant and Horner adjugate via Cayley-Hamilton universally (classical formal identity). Matrix powers p and outer exponents O(p²) polynomial in paid p,n,k; both detector minor degrees polynomial. Choose minimal field m with p^m>8 max(1,p*deg), so enumerate ≤p*8 max(1,p*deg) monic candidates deterministically by actual polynomial irreducibility guard: polynomial in paid p,input. No arbitrary irreducible generation or PIT claim. U true universal-open actual syntax/pointwise correctness proves guarded full proof existence uniformly in paid variable p; no need complete end-to-end arithmetic formalization of matrix theorem. Root's separate actual rank/sparse lower bound supports unconditional proof-transfer independence, not ordinary P vs NP.

APIs primeips3196.compile_ips/compile_paid older detector; tight3196.compile_tight/compile_tight_paid tighter detector; common primefield3196.parse(pkt,inputs,p,n), syntax_paid(Twire,n,Pwire,Kwire,pkt), evalids_paid(Twire,n,Pwire,Kwire,pkt,point), equations(T,n,k,x,Field). Original legacy p3 format not bitwise compatible; mathematical original equations unchanged, separate uniform native p3 controls.

## Native verification
Final native older detector cases: p3 n6,k7 actual original proof gates13,550, syntactic degree462, field degree9, minor6, bits662293; p5 n5,k5 gates6650, degree135 field6 minor1 bits296887; p5 n10,k11 gates88931 degree2550 field8 minor10 bits5324091. Actual supplied extension factors common zero and nonbase field correction for each,4 marked actual point identity checks,83 independently exhaustive quadratic Rabin-vs-root controls in p3,p5,p7. Both nonzero-defect examples three/five quadratic blocks plus extra actual rank-one summand vanishing on both supplied masks; no extension minimum claim.

Tight criterion native outside older guard: p3 n4,k5 rank defect4>pc=3 but≤(2p−1)c=5, actual 3840 gates/157641 bits field8 degree172 minor4; p5 n6,k7 rank defect6>pc=5 but≤9,17617 gates/886586 bits field7 degree654 minor6. Actual supplied extension common zero and both proof identities,2 independent field pairs. Nonidentity odd A determinant2 control actual p3 n4,k5 original proof157672 bits/3841 gates, one actual field pair and supplied common zero, confirms odd-prime determinant scaling.

Final optional p2 extension of same generic syntax/tight compiler works by L=E, ZL=Z_E, Kt empty, degree guard uses max(3,p) for ternary CP coordinates. Parser now admits p≥2, older compile_ips remains odd-only (bytes unchanged for odd primes). Actual p2 n4,k5 two split blocks plus nonzero rank-one summand annihilating both masks, detector rank4>2, proved original same generalized F2 field error packet120785 bits/3025 gates, actual supplied F4 common zero and one field pair. Thus generic tight compiler now uniform for all primes p≤paid n; separate legacy GF2 packet not reused. This native extension does not assert p2 uses earlier legacy codec bytes. Total tight controls four actual cases/four independent extension-field pairs/four supplied extension common-zero tests.

Lean Uniform3196 four principal checks (0 axiom-free), ordinary axioms/no sorryAx; actual scalar/ring displacement, noncomm telescoping, general power-factor identity, absorption of first term. General matrix rank bound, full byte parser and compiler/degree/theory transfer are external as stated. Both native complete scripts exit0. No public push.
