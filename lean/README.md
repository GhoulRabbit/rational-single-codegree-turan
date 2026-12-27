# Lean verification of single forbidden codegree densities

This is a partial formalization of version 2.1. The mathematical reference is the [version 2.0 source](https://github.com/GhoulRabbit/rational-single-codegree-turan/blob/80ee0ce43b6d1e385cb53527f71993d74ab97d05/paper.tex). Version 2.1 adds the formalization and describes its scope. All declarations below belong to the Codegree150 namespace of [Single150.lean](Single150.lean).

## Checked statements

- Lemma 12.2. The declarations `test_return_lcm` and `ordinary_return_lcm` use the actual neighborhood iterates, the least common multiple of 1 through q − 1, the specified return time and the specified depth. The first proof uses only nesting and the common-neighbor property of a list of q roots, with repetitions allowed. The second obtains the common-neighbor property by counting from the minimum codegree bound, with the explicit sufficient order condition n ξ > q. These proofs are valid even for ordered ternary relations. For a 3-graph take the relation to mean that the three distinct entries form an edge. A set of size at least m is encoded by a finite witness inside the given predicate.
- Proposition 12.3, ordinary product obstruction. `box_iteration` proves the exact product formula for all times. `ordinary_palette_exclusion` derives the contradiction to the cyclic rule from a nonempty family of tests, q + 1 distinct initial entries per coordinate, and q not dividing the lag. The premise on the lag is explicit. No choice of a numerical prime power is built into the proof.
- Lemma 16.1. `Sections.congruence` proves (16.1) for a coordinate and its complementary product, assuming closure, the phase equation, the relevant coordinate symmetries and the availability of a fresh compatible row with a completion in the complementary coordinates. `QuotientRules.phase_classification` constructs a bijection from the three-element set to any nonempty quotient of at most four classes with a symmetric completion law satisfying op(x, op(x,y)) = y and op(x,x) ≠ x. It proves the sum-one equation modulo three in both directions with an arbitrarily chosen starting class.
- Section 7. `cyclic_multiplicity` starts from the inequality for the sum of adjacent maxima and the positive count bounded by r. It proves that the count equals r and that every multiplicity equals one.
- Theorem 1.1, arithmetic stage. `all_uniformities` takes the spectra and the two triple properties as predicates. Its hypotheses are the zero constructions, the half transfer, the higher-uniformity transfer on rational inputs, the four-uniform construction, and the triple base, extraction and transfer rules. It proves the result for all integers k ≥ 3 and every rational in [0,1). The proofs work by descent on unreduced numerators. The triple step keeps alignment below 1/3 and explicitly separates the reciprocal endpoints.

The construction of the spectra, probabilistic sampling, asymptotic estimates, structural derivation of the quotient and its cardinality, aligned-product reduction, proof of the combinatorial transfer rules and enumeration of profiles remain in the mathematical manuscript and its separate computational supplements. In particular the arithmetic theorem is conditional on those rules.

## Offline reproduction

Use Python 3.10 or later with its standard library, Lean 4.19.0, and a prebuilt mathlib v4.19.0 checkout with dependencies in its standard Lake directory layout. Set the environment variables LEAN150_LEAN to the toolchain executable and LEAN150_MATHLIB to the mathlib root. From a fresh copy of this directory run

```
python -I verify.py
```

The script constructs LEAN_PATH locally and runs

```
lean -j 1 -DwarningAsError=true -o Single150.olean Single150.lean
```

The script checks the toolchain, rejects proof placeholders and unsafe shortcuts, compiles the source and examines all 39 explicit axiom reports. The permitted Lean foundations are propext, Classical.choice and Quot.sound. No additional axioms were used. The compiler transcript is [Single150.log](Single150.log). [VERIFIED.json](VERIFIED.json) records the argument vector, check time and hashes of the source, object and log. Its source_paper_sha256 refers to the cited version 2.0. The current release hashes are in the parent manifest. The object is built locally and its digest may depend on the build environment.

