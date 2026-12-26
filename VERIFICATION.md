# Rational codegree Turán densities of single hypergraphs

Version 1.0, 27 December 2026

## Statement and scope

For every k ≥ 5 and every rational y in [0,1), Theorem 1.1 gives a single finite forbidden k-graph with codegree Turán density y. Theorem 1.2 proves the exact map x ↦ 1/(r+1−rx) on single-forbidden densities x < 1/r, including irrational inputs, for each positive integer r. The first theorem uses numerator descent. The paper leaves the three- and four-uniform exact-realization questions open.

## Reproduction

Use XeLaTeX with Times New Roman and TeX Gyre Termes Math. Run the finite checks with Python 3.10 or later and its standard library. From this directory run

```
xelatex -interaction=nonstopmode -halt-on-error paper.tex
xelatex -interaction=nonstopmode -halt-on-error paper.tex
python check.py
```

The version supplied here has 18 pages, embedded fonts and resolved references. No overfull boxes or missing glyphs were reported. The recorded terminal output is in [checks.txt](checks.txt).

## Finite calculations

* For 7,805 reduced targets with denominators 2 through 160, the script computes the inverse steps, checks the strict domain and numerator decrease, and reconstructs the exact target using rational arithmetic.
* It examines 42,396 profiles for 6 ≤ k ≤ 10 and 2 ≤ r ≤ 7. It checks the availability of whole classes for every mixed root and the two forced outputs.
* For k = 5 it independently examines the color rules, with the two marks for r = 2, for 2 ≤ r ≤ 15. It checks 3,896 profiles, 56 tests of the additional root, 7,616 sample label lists and 43,611 proper color supports. The support check tests the two growth alternatives in Lemma 6.1.
* It enumerates 402,394 lists of r+1 distinct sets and 1,064 disjoint lists of r sets on small ground sets at the reciprocal thresholds, and 125,466 multiplicity vectors for the final counting argument.

The proofs of the asymptotic construction, uniform product exclusion and exact realization are in the article. The script supplies finite checks only. This release contains no Lean formalization.

## Proof checks

1. The family of witnesses has bounded order before the excess above the threshold is specified. The constants controlling the number of host copies may depend on that excess.
2. In the first round the union alternative supplies copies of the input graph. In the second, a new root meets a prescribed neighborhood in many rows. In the third, another pair of rows can be tested even if it consists of vertices introduced by the second round.
3. The distinguished coordinate is selected inside the product of the bases. Only this coordinate needs extra rows. For transverse columns, eliminating types according to the number of necessary coordinate deletions allows the number of factors to grow.
4. The exceptional five-uniform rule merges the extra color with a = −1 only when reading the second output. In the full-support case the two-neighborhood argument rules out ambiguity on large intersections. For smaller supports Lemma 6.2 gives a common row for the additional test. Lemma 7.1 then converts effective separation to actual separation.
5. In the final count one set may be shared by the two images. The equal-count case with a list of length r gives all r colors in an actual column and therefore contradicts the smaller-support assumption.

## Prior work and search

Comparison completed on 27 December 2026, Beijing time.

* [Gao, Pikhurko, Rong and Sun, Theorem 1.1 and Conjecture 1.2](https://arxiv.org/abs/2601.00758) give the finite-family result and pose the single-forbidden question. Their Definition 2.1 is the relevant extension construction.
* [Ai, Ding, Liu and Yang, Theorem 1.1](https://arxiv.org/abs/2607.06518) prove the exact transformation for r = 1.
* [Li and Liu, Theorem 1.2](https://github.com/xliu2022/singleton-transfer-lean/blob/c425fe4dbb47504170dacc565177cc22900f43bb/docs/forbidden_families-original.tex) transform a finite family using a selector parameter above an input-dependent threshold.
* [Tang and Zhou, Section 6](https://arxiv.org/abs/2609.18927) also ask the single-forbidden question for general minimum degree parameters.
* [Xiao and Yang, Theorem 1.1 and Lemma 2.1](https://arxiv.org/abs/2612.20082v1) prove denseness in the present uniformities and use a product of sampled types. [Nie, Theorem 1.2](https://github.com/GhoulRabbit/single-codegree-densities-four/tree/v1.0) gives the maps on the four-uniform closure. The present paper needs a fixed alphabet at the lower bound and a fixed product at the upper bound.
* [JuryBu, result 257](https://github.com/JuryBu/swarm_math/tree/11d9062345ab27c6d63d44b46cda119418903ac3/results/257_single_forbidden_codegree_turan_exact_1_over_q) records the reciprocal result for k ≥ 5 with gcd(k,Q) > 1. We checked the statement and its palette construction.

The search included original papers, preprints, journal pages, and public GitHub names, descriptions, READMEs and issues, including AI-assisted projects. Search terms included the two arXiv identifiers 2601.00758 and 2612.20082, the authors, and combinations of rational, single forbidden, codegree, co-degree, Turán, hypergraphs, density and realization. No prior result establishing all rational values for a single forbidden hypergraph in these uniformities was found in those searches.
