# Lean verification of single forbidden codegree densities

This is a partial formalization of version 2.1. The mathematical reference is the [version 2.0 source](https://github.com/GhoulRabbit/rational-single-codegree-turan/blob/80ee0ce43b6d1e385cb53527f71993d74ab97d05/paper.tex). Version 2.1 adds the formalization and describes its scope. All declarations below belong to the Codegree150 namespace of [Single150.lean](Single150.lean).

## Checked statements

- Lemma 12.2. The declarations `test_return_lcm` and `ordinary_return_lcm` use the actual neighborhood iterates, the least common multiple of 1 through q − 1, the specified return time and the specified depth. The first proof uses only nesting and the common-neighbor property of a list of q roots, with repetitions allowed. The second obtains the common-neighbor property by counting from the minimum codegree bound, with the explicit sufficient order condition n ξ > q. These proofs are valid even for ordered ternary relations. For a 3-graph take the relation to mean that the three distinct entries form an edge. A set of size at least m is encoded by a finite witness inside the given predicate.
- Proposition 12.3, ordinary product obstruction. `box_iteration` proves the exact product formula for all times. `ordinary_palette_exclusion` derives the contradiction to the cyclic rule from a nonempty family of tests, q + 1 distinct initial entries per coordinate, and q not dividing the lag. The premise on the lag is explicit. No choice of a numerical prime power is built into the proof.
- Lemma 16.1. `Sections.congruence` proves (16.1) for a coordinate and its complementary product, assuming closure, the phase equation, the relevant coordinate symmetries and the availability of a fresh compatible row with a completion in the complementary coordinates. `QuotientRules.phase_classification` constructs a bijection from the three-element set to any nonempty quotient of at most four classes with a symmetric completion law satisfying op(x, op(x,y)) = y and op(x,x) ≠ x. It proves the sum-one equation modulo three in both directions with an arbitrarily chosen starting class.
- Section 7. `cyclic_multiplicity` starts from the inequality for the sum of adjacent maxima and the positive count bounded by r. It proves that the count equals r and that every multiplicity equals one.
- Theorem 1.1, arithmetic stage. `all_uniformities` takes the spectra and the two triple properties as predicates. Its hypotheses are the zero constructions, the half transfer, the higher-uniformity transfer on rational inputs, the four-uniform construction, and the triple base, extraction and transfer rules. It proves the result for all integers k ≥ 3 and every rational in [0,1). The proofs work by descent on unreduced numerators. The triple step keeps alignment below 1/3 and explicitly separates the reciprocal endpoints.

The construction of the spectra, probabilistic sampling, asymptotic estimates, structural derivation of the quotient and its cardinality, aligned-product reduction, proof of the combinatorial transfer rules and enumeration of profiles remain in the mathematical manuscript and its separate computational supplements. In particular the arithmetic theorem is conditional on those rules.

## Lean 4.37.1

The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) pin Lean 4.37.1 and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The [build record](verification-4.37.1.json) gives the SHA-256 of [the source](Single150.lean), the dependency revisions and all 39 axiom reports. Direct compilation with the default warning policy produced no warnings. The original Python wrapper was not rerun.

The following 9 declarations now depend on `Classical.choice`.

* `Codegree150.QuotientRules.inject`
* `Codegree150.QuotientRules.no_two`
* `Codegree150.Sections.congruence`
* `Codegree150.Sections.replace_one`
* `Codegree150.fin_three`
* `Codegree150.inverse_interval`
* `Codegree150.large.mono`
* `Codegree150.period_least`
* `Codegree150.period_multiple`

30 previously checked axiom sets are unchanged.

In particular, the dependencies of `Codegree150.all_uniformities` are unchanged. Across all 39 declarations the only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

With Elan and Git installed, run the following in this directory.

```sh
lake update
lake exe cache get
lake env lean -j 1 Single150.lean
```

The final command checks the file and prints the dependencies of the 39 named declarations. Compare them with the `axioms` entries in the record, ignoring the order within each set. The previous verification scripts, checksums and transcripts belong to the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/rational-single-codegree-turan/tree/0fd049012b7b2f8a2776d9beb24afab72129a81c/lean). The arithmetic induction uses the stated transfer rules and the zero, half, higher-uniformity, four-uniform and triple inputs. The paper proves the combinatorial reductions.
