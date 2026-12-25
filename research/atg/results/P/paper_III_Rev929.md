# Paper III Rev929 final integration and reference verification

Source/PDF: `manuscripts/PAPER_III_Trace_Resource_Hierarchies_Rev929.tex/.pdf`. Prior verified-reference 35-page version remains unchanged; detailed audit of its 18 public entries and private companion is `refaudit_III_932.md`. Rev929 retains the accessible abstract and original mathematical body, adding natural finite-automaton/graph certificate consequences, a distinct canonical length-initial CFG endpoint context and the PI934 exact unary pumping reversal. Three proof illustrations are embedded vector TeX pictures; no external assets needed.

## Six additional primary references

| Key | Metadata verified | Primary source and substance |
|---|---|---|
| ajtaiPHP | Miklós Ajtai, *Complexity of the pigeonhole principle*, FOCS 1987 | [Author's IBM institutional publication record](https://research.ibm.com/publications/complexity-of-the-pigeonhole-principle) identifies authorship, proceedings, year, and original constant-depth proof lower bound. Cook–Nguyen's existing bibliography entry supplies the corresponding canonical V⁰ independence context. |
| nguyenthesis | Phuong Nguyen, *Bounded Reverse Mathematics*, University of Toronto Ph.D. thesis, 2008 | [Author PDF](https://www.cs.toronto.edu/~pnguyen/studies/thesis.pdf), title page, Proposition 3.32 and Definition 3.33: the SinglePATH axiom defining VL over V⁰, with explicit functional graph path. |
| clo | Lijie Chen, Jiatu Li, Igor C. Oliveira, *Reverse Mathematics of Complexity Lower Bounds*, version dated October 4, 2024 | [Authors' preprint](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/CLO24.pdf) confirms exact author/title/version and the PV₁ communication Equality reversal to WPHP(PV). The bibliography labels the cited version a preprint, not the later publication. |
| lecook | Dai Tri Man Lê and Stephen A. Cook, *Formalizing Randomized Matching Algorithms*, LMCS 8(3:05), 2012, pp. 1–25 | [Journal full text](https://lmcs.episciences.org/973/pdf), title page and Appendix A, Theorem A.5 confirms Hall in VPV and Theorem A.1 confirms Berge. |
| fernsol | Ariel Fernández and Michael Soltys, *Feasible Combinatorial Matrix Theory*, 2013 preprint | [Author arXiv record](https://arxiv.org/abs/1303.6453) confirms exact metadata and abstract's König/Hall results in LA with restricted induction. Preprint version explicitly indicated. |
| bhps | Y. Bar-Hillel, M. Perles, E. Shamir, *On formal properties of simple phrase structure grammars*, STUF 14(1–4), 1961, pp. 143–172 | [Publisher DOI record](https://doi.org/10.1524/stuf.1961.14.14.143) confirms exact metadata; publisher full text is access restricted, and the contribution cited is the classical standard pumping theorem, not the new bounded-arithmetic reversal. |

The six source URLs all appeared in the final PDF URI annotations. All 24 public bibliography entries have primary links; the 25th entry is a private companion, **not a published reference**.

## PDF validation

Three-pass pdfTeX compile completed successfully; no undefined references, citations, or other new errors. The only warning is the inherited 1.354pt overfull horizontal box. The PDF has **40 pages**. All LaTeX HTTPS destinations are exactly present as PDF URI annotations. The two private destinations are verified as relative GoToR links to existing files, `PAPER_I_Trace_Independence_Rev929.pdf` and archive-only `PRIME_DENSE_TRACE_HIERARCHIES_852.pdf`. They work only with the indicated PDFs in the same directory and a viewer that permits cross-file links; no public URL is implied.

Figure 1 (p. 13): pure and two prime-indexed dense chains, anchors incomparable, cross-comparisons not inferred from drawing. Figure 2 (p. 20): exact Pareto profile coordinates and a separate actual deductive-order diamond, strict common meet over coordinatewise minimum. Figure 3 (p. 34): selected isolated points in a compact crossed family and retained limit. All rendered and visually checked; labels revised for legibility.

Final URI annotation counts are recorded below.

37 HTTPS URI annotations (35 distinct destinations), 3 local GoToR annotations, 135 total link annotations including internal references.
