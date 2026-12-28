<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator checked the five statements.**

Lean proves existence of periodic limits and reflection realizations and the density of the linear span of the word classes without literature inputs. All main theorems of the paper are proved given the cited inputs listed below for the correlation and gap results. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepts the proofs with their stated hypotheses. | Passed |
| nanoda | An independent proof checker agrees with Lean on all five comparison targets. | Passed |
| Comparator | The five proved theorems match their stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_transfer_gap_2d_on_models/
<!-- LIVE-LINKS-END -->

# One spin component detects the full transfer gap

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_transfer_gap_2d_on_models/tree/main/lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_transfer_gap_2d_on_models).

For N ≥ 3 and positive finite inverse temperature, under the hypotheses below, consider the zero-field bilinear model of unit spins on the square lattice. In its periodic plane state, one coordinate of one spin detects the slowest exponential decay rate above constants. Restricting to vectors fixed by every rotation can increase the gap by at most a factor of two. A periodic limit here means convergence of all coordinate monomials along growing even square tori.

All five results use cited inputs. The existence assertions in the first row are proved without them.

| Result | Lean declaration | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | `Spin.transfer_gap` | For N ≥ 3 and positive finite inverse temperature, periodic limits exist. Each has a probability law, and every law with these moments admits a bounded-local reflection realization. Under the cited inputs the axial correlations of one coordinate are positive. Their logarithmic decay rate equals the positive full gap. The invariant gap is between that rate and twice that rate. |
| Theorem 1.1, one-loop law | `Spin.one_loop_sphere` | For fixed N ≥ 4, each of the three masses m satisfies −log(m)/β → 2π/(N−2) as β tends to infinity. |
| Remark 1.2 | `Spin.inversion_four` | For N = 4 and positive inverse temperature, the invariant gap equals twice the spin mass. |
| Theorem 2.1 | `Spin.finite_sphere` | For N ≥ 2 on a finite ferromagnetic graph with independent uniform reference spins and two nonempty disjoint finite sets of labels, the absolute covariance is at most 64ⁿ n! times the largest absolute cross correlation of one fixed coordinate. Here n is the total number of factors. Sites and coordinates may repeat. |
| Lemma 2.2 | `Spin.sphere_stability` | For N ≥ 2 on a finite ferromagnetic graph and real vectors perpendicular to the distinguished coordinate with norm at most one, the charged generating polynomial defined below has real coefficients, is nonzero when every imaginary part is positive, and satisfies the Rayleigh determinant inequality for two distinct labels outside K at all real assignments on K. |

Comparator checks the five declarations above. The library also proves three supporting results without literature hypotheses. They are not separate comparison targets.

| Construction | Lean declaration | Conclusion |
| --- | --- | --- |
| Sections 1 and 3 | `Spin.periodic_realization` | For N ≥ 3 and β > 0, periodic limits exist and every such limit admits a transfer realization with a dense class map from continuous functions. |
| Section 3 | `Spin.bounded_local_completion` | For N ≥ 1 and β > 0, given a periodic limit, a transfer realization and a bounded-local completion as specified below, the word vectors span densely and a dense continuous class map exists in the same space. |
| Sections 1 and 3 | `Spin.periodic_local_realization` | For N ≥ 3 and β > 0, every periodic limit has a probability law. For every law with those moments Lean constructs the transfer operator and orthogonal substitutions on the bounded-local completion. |

## Assumptions and scope

The cited external inputs are explicit typed hypotheses. They are not proved here.

Here β is inverse temperature, with each nearest-neighbor bond counted once and the weight proportional to exp(β times the sum of the spin dot products). The full gap is measured off constants. The invariant gap is measured off constants inside the SO(N)-fixed space. The charged letter for a spin s, distinguished index o and transverse vector v is v·s − i sₒ. The polynomial is the expectation of the product of 1 plus the corresponding variable times its letter.

The finite theorems use N ≥ 2, independent unit spins with normalized Euclidean surface measure and a finite list of edges of nonnegative strength. The input from D’Ambrosio, Theorem 5.1, is polynomial nonvanishing for identity edge rotations, one field factor per label and a common positive integer exponent k with each edge strength divided by k in [0,1]. Theorem 1.1, including its one-loop law, and Remark 1.2 also use this nonvanishing input, on each torus of side 2j+4 for j ≥ 0, for all finite sets of labels at the positive inverse temperatures in question. The exponential Gibbs weight and its normalization are explicit. Given D’Ambrosio’s nonvanishing, Lean proves the inequality in Theorem 2.1.

The Lean proof of axial positivity uses Theorem 2.1 and thus D’Ambrosio. The paper obtains positivity by a direct conditional argument. For N ≥ 4 the paper applies Goel’s result to the vector representation. Lean uses the joint charged-sector statements of the same theorem.

The gap comparisons apply to any periodic moment limit with its site-reflection realization and a dense continuous class map. At fixed temperature, `Spin.transfer_gap` also accepts a bounded-local completion in place of that map. The construction follows [Goel §5.2](https://doi.org/10.5281/zenodo.25648945) and §3 of this paper. The operator fixes the unit vacuum and commutes with every orthogonal substitution on words. The completion map has dense range and sends coordinate products to their word classes. For the one-loop limit the transfer family is indexed by all real β. Data for β ≤ 0 can be copied from β = 1.

For N = 3, Barez’s introduction and Theorems 1 and 2 supply the identification of the periodic limit as a stationary Gibbs law and its uniqueness among stationary Gibbs laws. The Gibbs kernels and finite free-square weights use the same inverse temperature and uniform sphere law. *Exponential decay in two-dimensional classical O(n) models* (reference 9 in [the paper](https://doi.org/10.5281/zenodo.25684615)), Theorem 1.1, supplies the axial estimate Cqʰ for dot products in free squares, with C > 0 and 0 < q < 1 independent of the side and starting site. Lean proves the passage from the translated free squares to the stationary state. For N ≥ 4, [Goel, Theorem 1.1](https://doi.org/10.5281/zenodo.25648945), supplies the joint charged-sector gap and, for the family result, its one-loop law. Only the equality in Remark 1.2 uses the inversion-even bound above constants from *Exact mass asymptotics for the two-dimensional O(4) lattice model* (reference 8 in [the paper](https://doi.org/10.5281/zenodo.25684615)), Proposition 2.3.

A bounded-local completion consists of a probability law with the specified moments and a class map linear on bounded measurable local functions. It has the paper’s reflection form and dense local image. Its monomial classes equal the word vectors of the transfer realization. Lean constructs such a map on the word space and proves that time translation and simultaneous orthogonal substitutions act there as in the paper. The Gibbs identification and uniqueness used at N = 3 remain literature inputs. The result concerns the norm on a sector. It asserts neither attainment by an eigenvector nor uniqueness for arbitrary boundary conditions.

## Verification

With elan and Git installed, run the following command from this folder.

```sh
bash scripts/check.sh
```

The eight declarations in the axiom check should each report exactly the three standard foundational axioms. Comparator should end with “Your solution is okay!” These checks concern Lean statements. The [proof guide](WHAT_TO_READ.md) explains their relationship to the source and the [claim map](CLAIM_MAP.tsv) identifies each result.

Copyright (C) Dave Goel 2026–now. All rights reserved.
