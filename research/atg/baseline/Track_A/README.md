# Track A research handoff • model v1

Begin with Geometry_and_Independence_Research_Plan.pdf, pages 2–5. Page numbers refer to the PDF footer. A section number is one lower than the page number. The TeX source is a searchable alternative. No previous conversation, credentials, hidden research file or live model is required.

## Launch

1. Use Python 3.10 or newer without optimization switches. From this directory run `python checks.py > actual.json`. Compare the parsed JSON against expected.json with `python -c "import json; assert json.load(open('actual.json')) == json.load(open('expected.json'))"`. No external packages required. The tests are controls. A passing run does not certify an asymptotic claim.
2. Assign roles from WORK_ORDERS.md. With four agents start L, G, E, R concurrently and have them exchange drafts for cross-review. With more capacity start X and D now. A starts with the simulator, then integrates the archive when R freezes its interface. Z works separately on proof-theoretic scope.
3. Give each agent the paper, the common contract in WORK_ORDERS.md and its own order. Write under results/ROLE/. The coordinator merges statuses in claims.csv after independent review. Use CLAIM_TEMPLATE.md for every proposed theorem or counterexample. No private project notes are required.
4. Start with a single cycle. Stop workers from building a theorem on a disputed dependency. A delimited negative result is acceptable. Preserve minimal counterexamples.
5. To rebuild the paper on a standard TeX Live installation, run `pdflatex -halt-on-error Geometry_and_Independence_Research_Plan.tex` twice. Packages are declared at the top of the source. The PDF is supplied.

## Decision after cycle one

Check that both implementations agree on the deadline and malformed inputs. Cross-check the proof directions. Ask which cheap execution defeats the proposed geometry. Record the strongest remaining valid statement. Authorize a native-time claim only after the simulator, uniformity and budget are reviewed. No goal in claims.csv is an instruction to assume its conclusion.

## File map

- checks.py contains the binary CNF builder, parser, verifier, machine encoder, simulator, failure predicate and finite controls. It is an external simulator. Its Python time is irrelevant to the native clock.
- expected.json records the reference outputs. Subsets are bit masks, with the low bit denoting the first site.
- claims.csv is an initial ledger. Dependencies use claim IDs. A slash between dependency sets denotes alternative routes.
- WORK_ORDERS.md gives prompts, acceptance tests, roles and review partners.
- CLAIM_TEMPLATE.md is the handoff form. SHA256SUMS.txt records the delivered files.
