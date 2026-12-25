# Cycle1039 — actual VPV proof calculus and intrinsic formation codes

Four new clean core modules, pinned Lean 4.26.0 and official Mathlib
v4.26.0. 38 audited theorems (16+6+6+10); previous Cycle1038
theory/model sources unchanged.

GrammarVPVProofSemantics (16): actual typed capture-avoiding term and
formula substitution, lifting below universal binders, instantiation
with a term, weakening via fresh typed variable, generic operation
model semantics, all substitution/evaluation laws. Actual standard
and cut interpretations exactly coincide with their former semantics,
both satisfy VPVExpanded.

GrammarVPVLK (6): actual classical multi-conclusion sequent proof
system over the typed syntax; identity, universal-theory axiom with
genuine arbitrary typed term substitution, bottom on left, structural
exchange/weakening/contraction via list membership, cut, implication
left/right, unrestricted universal left/right with exact eigenvariable
condition by context lifting, equality reflexivity and capture-avoiding
replacement in arbitrary formulas, compact open-matrix implication
unfolding both ways. All rule soundness proved by induction on actual
Derive; no externally assumed soundness. N_term_independent is
syntactic independence of the exact sorted closed named statement
in VPVExpanded, including its actual negative. This is a standard
implication/falsum/universal classical LK presentation (usual other
connectives as classical abbreviations). It is not a literal parser
of published CN LK2 proof files or a formal equivalence with all
other proof presentations; the logical rule semantics are kernel checked.

GrammarVPVFormation (6): mutual indexed inductive Code, CTerm,
CMatrix following CN Definition 8.1. No opaque operation leaf:
old zero/one/add/mul/length, predecessor and fSE; comprehension/min
from a genuinely formed open formula and literal old bound; limited
recursion from genuinely prior formed base and step codes plus old
bound. Mutual recursive interpreter produces actual bounded Op
objects and terms/matrices verified in Cycle1038. Every code's
defining axioms belong to the checked VPVExpanded axiom family,
and actual CodedVPV formed-code theory is a subset thereof with
both actual standard and cut models. This replaces the informal
finite-formation-code induction from the prior cycle by kernel
checked intrinsic formation syntax and axiom mapping.

GrammarVPVFormedPower (10): concrete intrinsic CN formation codes
for actual named marked and power2Raw functions. Each decision
is finite bounded minimization of the complement at bound 1, thus
returns 1 exactly when the predicate holds. Power's substantive
integer test is original no nontrivial odd divisor, using bounded
odd and divisor witness searches with literal old raw-length bounds.
The raw-data bit test is a third bounded minimization of any nonzero
nonmarker bit; canonical marker and positive length handled exactly.
marked_code_correct and power_code_correct prove pointwise equality
to actual executable Cycle1037 decisions for every canonical string,
including empty and malformed-for-language inputs. No abstract
Cobham choice needed for these two names.

The concrete valid grammar and CYK membership name codes are still
the precise remaining external Cobham interface; their genuine
standard executable algorithms and ordinary polynomial-time
resource analysis were established in Cycle1037. The published
Cobham characterization (CN Theorem 6.16, Definition 8.1, §8.1) is
the external paper bridge, but the full concrete formation-code
compilation of those two algorithms is not asserted. Binary PV1
remains distinct. No result about P≠NP is claimed.

Primary source: Cook–Nguyen, Logical Foundations of Proof Complexity,
§8.1 Definition 8.1/8.2, and §6.2 Theorem 6.16:
https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=186
https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=137

Reproduce after the full Cycle1038 chain:
    for m in GrammarVPVProofSemantics GrammarVPVLK GrammarVPVFormation GrammarVPVFormedPower; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done

d159b9cce104f9c52cf55f5835a3a5da012a744f61414d7aeeacfce647385607  research/atg/formalization/GrammarVPVProofSemantics.lean
ae2a0052621b227d9a07ec63e848aa6ed1c8aa516d89b865315d9272acd8dd42  research/atg/formalization/GrammarVPVLK.lean
ab96a65c3f91583f743ed401ee3743f8df1bed6db6ab1c2790299088663954d7  research/atg/formalization/GrammarVPVFormation.lean
45bd04086e2bdef8d5cef2855748bce99b51f74b0cbeed6bf410f51ed003f7ed  research/atg/formalization/GrammarVPVFormedPower.lean

Additional clean module GrammarVPVCodedLK (4 audited theorems):
actual marked and power formed names agree with prior executable
names in cut as well as standard model, by capply extensionality.
coded_original_independent is an unconditional syntactic nonproof
of both sides of the existing literal N_term in the actual intrinsic
code-generated axiom theory used inside its universal operation
expansion. This gives 42 checked theorems across five new modules.
The whole preceding four-module source replay and fifth module compile
exit0, no sorryAx, no custom axioms. Audit GRAMMAR_VPV_LK_AXIOMS.txt.
Compile GrammarVPVCodedLK after GrammarVPVFormedPower.

GrammarVPVCodedNamed.lean.draft is an explicitly UNVERIFIED optional
name-replacement extension attempting a separate conditional literal
coded sentence with arbitrary future valid/CYK formation code inputs.
Dependent tuple evaluation and defeq timeouts remain. No theorem from
this draft is claimed or imported; it must not be compiled as a source.
b219ecb7fe39d1d347b1648ffac6e4e84de0b9404b55e21a161bf33e44607592  research/atg/formalization/GrammarVPVCodedLK.lean
