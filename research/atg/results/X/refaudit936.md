# X936 — independent bibliography/annotation quality control for the three verified-reference drafts

Scope: P930/P931/P932 audit reports, their exact corresponding `*_Verified_References.tex/pdf` artifacts; no edits. Cross-checked every reported bibliography key against actual source and all bibliography hyperlink targets against PDF annotation data; reopened a selected set of primary endpoints (including recent/frequently confused references and reported inaccessible ones). This is a second audit of reference identity and presentation, not exhaustive re-reading of all 40 public-entry occurrences or proof/novelty clearance.

## Inventory and actual annotation verification — PASS

Using PyMuPDF, enumerate all PDF pages, independently collect URI and GoToR annotations, parse every LaTeX bibliography item and href, normalize TeX escaped # to literal URI fragment, compare per entry. Every listed bibliography target has matching actual annotation, each citation entry has at least one annotated target, no missing external link. Text bounding-box extraction confirms each URI annotation lies on the corresponding descriptive hyperlink, including wrapped labels and page breaks. Distinguish actual URI annotation existence from network reachability.

| manuscript | bibliography keys counted (public + private) | pages / bytes | actual external annotations / distinct URI targets | local annotations |
|---|---:|---:|---:|---:|
| I | 13 + 0 | 22 / 362205 | 23 / 20 | 0 |
| II | 9 + 0 | 12 / 296117 | 19 / 18 | 0 |
| III | 18 + 1 | 35 / 453247 | 30 / 29 | 2 |

Paper I exact keys: cn, pollett2000, pollett2002, smolensky, pich, oliveira, schlesinger, bip, locality, datta, bl, nguyen, cg. All cited. Bibliography has 21 href occurrences (20 distinct) since both Pollett works link to same author publication list; line wraps give 23 annotations, not 23 different websites.

Paper II exact keys: cn, bm, oliveira, schlesinger, cr, pich, bg, it, jha. All cited. The official conference program LaTeX href `https://ieee-focs.org/focs1989/program.pdf\#page=12` has actual annotation ending `#page=12` not backslash. Wrapped author-list descriptor gives two annotations of one URI.

Paper III exact keys: kt, muller, jerabek, nc06, cn, smolensky, bl, replacement, modcount, henkvisser, lindstrom, artbek, blr, ff, mv, xu, williamsacc, mwacc, companion. Only bl remains bibliography-only, correctly disclosed by P932 as background and not a substantive inline theorem citation. Could omit uncited item in eventual submission or attach a genuine background citation, not necessary in private draft. All 19 entries have real annotated targets, including the explicitly private cross-reference.

SHA256 exact audited versions (not a later illustrated/integrated revision):

- I TeX 4196d9003590ca676bd1c721ad9579928f827d97ef70efa3901caa8ee394cc34; PDF e6965bfa23938eb04b23f0d6163792be25de6751440e37339805f596f2a002c7.
- II TeX 94b694f8a60d3ead4226b7f3af3546b04bf98532bc911a69f3403e6b2794a869; PDF 78b284cd727d6825574e41e58f8e8e27df579610ecf0e639461a7d564dc1f20d.
- III TeX 867257f7f8dd86dfa9db6fce3ef266d5caf4725e748a9d01d4df9b9552a2bb08; PDF 3e96b58ee0b9d0280df13c8df1b5a0c34cad857e0a90edf2bb907baf3cd214ba.

## Primary-source rechecks and scope

P930/P931/P932 all reconcile bibliography keys and metadata with the actual revised sources. No material invented citation discovered. Selected independent direct primary reopens confirmed:

- [Agni Datta arXiv v1](https://arxiv.org/abs/2612.38071v1), actual submission 23 Dec 2026, abstract includes iterated-permutation fixed-point average-case circuit lower, preliminary version. Not attributed new arbitrary-subpower extension. [Nguyen 2007 draft](https://www.cs.toronto.edu/~pnguyen/studies/VNC1.pdf) actual title/date/author, canonical formula value framework as reported; manuscript properly distinguishes published 2009 article and earlier draft. [Pinned Schlesinger source](https://github.com/cslib-community/cslib-frontier/blob/438c4c954309b3a7af8405253ddf7dda0152a58f/CslibFrontier/Logics/BoundedArithmetic/SazonovSAT.lean) accessible at exact hash (software, not journal or a syntactic PV formalization). [Oliveira arXiv](https://arxiv.org/abs/2504.04416) correctly identifies author/title/date, SIGACT News column 124 and publication DOI. [Pollett author publication list](https://www.cs.sjsu.edu/faculty/pollett/papers/) confirms two final publication years/pages and R. Pruim; revised sources label the 2003 linked author draft separately. [IBM Carmosino–Grosser record](https://research.ibm.com/publications/student-teacher-constructive-separations-and-unprovability-in-bounded-arithmetic-witnessing-the-gap) confirms title/authors/2025 STOC; cites standard constructive refuter context, not identical new sparse countermodel. ECCC revised source had temporary 503 noted in P930; report uses primary cached text and durable IBM link.
- [Impagliazzo–Tardos coauthor record](https://www.renyi.hu/~tardos/publications.html) item 6 confirms FOCS 1989 pages 222–227 and states earliest eleven paper electronic copies lost. [Official 1989 program page 12](https://ieee-focs.org/focs1989/program.pdf#page=12) directly confirms exact title with “Problems” and both authors, resolving shorter variation on coauthor's listing. Full theorem text NOT independently available, correctly expressly disclosed; prior context only, no theorem claim from this item. [Bydžovský–Müller publisher link](https://link.springer.com/article/10.1007/s00153-019-00681-y) crawler failed on this second audit (P931 observed primary text and provides author PDF), not evidence of nonexistent citation.
- [Jeřábek author abstracts](https://users.math.cas.cz/~jerabek/papers/ABSTRACTS.html) confirms 2015 AML 54 pp359–394 and actual DOI target 10.1007/s00153-014-0414-7 even though resolver unavailable to this crawler. [Cook–Thapen arXiv](https://arxiv.org/abs/cs/0409015) confirms title/authors and actual varying independence hypotheses. [Blum–Luby–Rubinfeld publisher](https://doi.org/10.1016/0022-0000(93)90044-W) independently opens exact article (1993 JCSS 47(3) 549–595) now, despite P932's earlier resolver issue. [Buss–Kołodziejczyk–Zdanowski university record](https://bazawiedzy.uksw.edu.pl/info/article/UKSW526a2538cbde486cae8b9c084a6752a2) confirms 367(11) 7517–7563, 10.1090/S0002-9947-2015-06233-3. ECCC TR13-003 temporarily 503 and ACM DOI not accessible in crawler when independently retried; P932 has prior primary ECCC evidence and correct metadata, not independently re-reading unavailable full text now. No reason to claim every external URL live at delivery time. Dual links to exact author or preprint sources improve durability.

Important distinction: a complete bibliographic audit with clickable PDF links is not an assurance that all publisher full texts are accessible free, current, or that the manuscripts' theorems are peer reviewed. P931's inaccessible IT89 source is clearly disclosed and only bibliographic context. Paper III's private companion expressly local, not public authoritative evidence. P930's Sazonov prior is semantic true universal theory/verified acceptance, not mechanization of new ordinary terminal model. Published theorem citations distinguished from manuscript claims across all three.

## Local cross-link delivery caveat — actionable, not false citation

Paper III page 35 has two genuine GoToR relative-file annotations:
- `PAPER_I_Trace_Independence_Accessible_Abstract.pdf`
- `PRIME_DENSE_TRACE_HIERARCHIES_852.pdf`

Both files exist beside the audited manuscripts, and text explicitly says private drafts, requires same folder. These links target an earlier accessible-abstract version of Paper I and the old prime-indexed private draft, NOT necessarily the final files user receives. Separate standalone PDFs on mobile may not resolve either local target or may block local links entirely. For final package prefer reference to actual delivered final Paper I filename and include required private prime-indexed companion if retaining clickable local link; otherwise plainly label earlier local draft citation and lack of included file, without pretending an externally accessible URL. This is not a missing PUBLIC link or citation hallucination. No edits made as instructed; root notified.

**Verdict:** PASS public reference identity inventory and exact annotated hyperlink coverage, with explicit historical full-text/temporary network access limits and private-link packaging caveat. If diagrams or new theorem sections/citations are added after these exact revisions, re-run bibliography inventory and annotation extraction on the final PDFs. No external submission or novelty guarantee.
