# Rational codegree Turán densities of single hypergraphs

Version 2.1, 27 December 2026

## Scope

Theorem 1.1 treats every k ≥ 3 and every rational in [0,1) with one finite forbidden k-graph. It answers [Gao, Pikhurko, Rong and Sun, Conjecture 1.2](https://arxiv.org/pdf/2601.00758#page=2). Corollary 1.2 gives denseness, as asked in [Mubayi and Zhao, Section 5](https://math.gsu.edu/yzhao6/codegree.pdf#page=14). Theorem 1.3 treats a further transformation for k ≥ 5, including irrational inputs. The paper concerns the codegree parameter.

The [first version](https://github.com/GhoulRabbit/rational-single-codegree-turan/tree/v1.0) gave the proof for k ≥ 5. The [four-uniform preprint](https://github.com/GhoulRabbit/single-codegree-densities-four/tree/v2.0) contains the four-uniform construction and an earlier, separate approximation argument. This version includes both exact arguments and the proof for triples. Section 2 supplies common product, sampling and extension lemmas. The proofs for k ≥ 5, k = 4 and k = 3 are in Sections 3–7, 8–11 and 12–18, respectively.

## Reproduction

Use XeLaTeX with Times New Roman and TeX Gyre Termes Math. Compile twice, or until references stabilize. Use Python 3.10 or later with its standard library. Keep assertions enabled.

```
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
python -I check.py
```

The driver [check.py](check.py) runs four programs. Compare the output with [checks.txt](checks.txt).

- [higher.py](higher.py) checks inverse descent for 7,805 rational targets, the crossing rules, supports in uniformity five, intersections and multiplicity counts.
- [four.py](four.py) checks 12,231 rational inputs, marked completions, transitions on one-color edges and the cyclic interval count for the four-uniform construction.
- [verify.py](verify.py) starts from the palettes, generates supports and performs the finite classifications of Sections 14–17. Appendix A describes the enumeration and its pruning rules.
- [crosscheck.py](crosscheck.py) constructs the admissible triples independently. It searches by extending sets of words, checks all proper nonempty subsets for closure and uses elimination modulo three for the phase equations. It also tests descent for 76,115 positive reduced fractions, 107,184 marked updates and 252,754 cyclic subsets.

For triples the two implementations give the following numbers of surviving supports.

| Colors | Length 2 | Length 3 | Length 4 | Length 5 |
|---|---:|---:|---:|---:|
| 3 | 18 | 6 | 6 | 6 |
| 4 | 333 | 39 | 11 | 11 |
| 5 | 36 | 16 | 21 | 6 |

For four and five colors the respective phase classifications have 141 and 61 nonempty admissible sets, of which 20 and 16 are maximal. Both programs also check the two- and three-column assertions of the finite classification.

The finite classifications enter the proof for triples. The additional sample calculations illustrate the unrestricted arguments in the manuscript. The product, compactness and limiting arguments are proved on paper. The [Lean source and reproduction instructions](lean/README.md) cover Lemma 12.2, ordinary box iteration and palette exclusion, the one-coordinate congruence and three-phase quotient in Lemma 16.1, the cyclic multiplicity count in Section 7, and the all-uniformity rational induction with the combinatorial theorems as hypotheses. The formalization is partial. The Python enumerations above remain separate.