# Rational codegree Turán densities of single hypergraphs

Zirun Nie · Qiuzhen College, Tsinghua University · Version 1.0, 27 December 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Checksums](SHA256SUMS)

We prove Conjecture 1.2 of Gao, Pikhurko, Rong and Sun for all uniformities k ≥ 5. Every rational in [0,1) is the codegree Turán density of a single forbidden k-graph.

[Verification](VERIFICATION.md) covers the inverse descent, crossing rules, five-uniform color supports, witness intersections and multiplicity counts. The uniform arguments are proved in the paper.

## Verification

Compile paper.tex with XeLaTeX until the references stabilize. The fonts are Times New Roman and TeX Gyre Termes Math. The paper gives mathematical proofs. This version does not include a Lean formalization.

The [reproduction notes](VERIFICATION.md) describe the [finite checks](check.py) and their [recorded output](checks.txt).

## Problem and version links

[Gao, Pikhurko, Rong and Sun, Conjecture 1.2](https://arxiv.org/pdf/2601.00758#page=2) · [Paper page](https://ghoulrabbit.github.io/rational-single-codegree-turan/) · [Version 1.0](https://github.com/GhoulRabbit/rational-single-codegree-turan/tree/v1.0) · [Citation](CITATION.cff)

Is every rational in [0,1) a codegree Turán density of one finite forbidden k-uniform hypergraph? For k ≥ 5, if x < 1/r is a single codegree Turán density and r is a positive integer, then so is 1/(r+1−rx). This exact transfer, valid even for irrational x, realizes every rational in [0,1) by descent on the numerator. Three rounds of neighborhood witnesses give one fixed product regardless of the excess over the threshold. The exact problem for k = 3 and k = 4 remains open.

对每个 k≥5 和每个小于 1 的非负有理数，都存在一个有限 k 元超图，只禁掉它就能精确得到指定的共度图兰密度。证明对单禁图密度 x<1/r 实现了变换 1/(r+1−rx)，用三轮邻域见证固定同一个禁图。三元和四元的精确实现仍待解决。

Zirun Nie. Rational codegree Turán densities of single hypergraphs. Preprint, version 1.0, 27 December 2026. https://github.com/GhoulRabbit/rational-single-codegree-turan/tree/v1.0
