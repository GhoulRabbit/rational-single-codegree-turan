# Rational codegree Turán densities of single hypergraphs

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0, 27 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Checksums](SHA256SUMS)

We prove Conjecture 1.2 of Gao, Pikhurko, Rong and Sun in full. For every k ≥ 3, every rational in [0,1) is the codegree Turán density of a single forbidden k-graph.

The new case in version 2 is k = 3. The paper gives a common proof framework and includes the full arguments from [version 1 for k ≥ 5](https://github.com/GhoulRabbit/rational-single-codegree-turan/tree/v1.0) and the [four-uniform preprint](https://github.com/GhoulRabbit/single-codegree-densities-four/tree/v2.0).

## Verification

Compile paper.tex with XeLaTeX until the references stabilize. The fonts are Times New Roman and TeX Gyre Termes Math. The paper gives mathematical proofs. This version does not include a Lean formalization.

Run the [finite checks](check.py) and compare with the [recorded output](checks.txt). Two independent implementations verify the finite classifications used for triples. The [reproduction notes](VERIFICATION.md) specify the scope of each check.

## Problem and version links

[Gao, Pikhurko, Rong and Sun, Conjecture 1.2](https://arxiv.org/pdf/2601.00758#page=2) · [Mubayi and Zhao, Section 5](https://math.gsu.edu/yzhao6/codegree.pdf#page=14) · [Paper page](https://ghoulrabbit.github.io/rational-single-codegree-turan/) · [Version 2.0](https://github.com/GhoulRabbit/rational-single-codegree-turan/tree/v2.0) · [First edition](https://github.com/GhoulRabbit/rational-single-codegree-turan/tree/v1.0) · [Citation](CITATION.cff)

Is every rational in [0,1) the codegree Turán density of a single forbidden k-uniform hypergraph for every k ≥ 3, including 3-graphs and 4-graphs? Theorem 1.1 realizes every rational in [0,1) in every uniformity k ≥ 3. This also answers the denseness question of Mubayi and Zhao. A single finite product is chosen before the excess in minimum codegree is specified. In the case of triples we prove a realization property for products with aligned phases modulo three. For four vertices per edge we use cyclic marks. For k ≥ 5 we prove the transfer x ↦ 1/(r+1−rx) on single codegree densities x < 1/r, including irrational inputs.

给定任意整数 k≥3 和任意非负有理数 y<1，都有一个有限 k 元超图 F，只禁掉 F 时极限最小共度比例恰为 y。由此也解决了 Mubayi 和 Zhao 的单禁图共度图兰密度稠密性问题。第 2 版首次给出三元证明，并在同一个有限测试引理下纳入四元与更高阶的证明。

Zirun Nie. Rational codegree Turán densities of single hypergraphs. Preprint, version 2.0, 27 December 2026. https://github.com/GhoulRabbit/rational-single-codegree-turan/tree/v2.0
