# The Laplace Transform on Time Scales Revisited in Lean 4

Lean 4 (`v4.36.0`) formalization of **John M. Davis, Ian A. Gravagne, Billy J. Jackson, Robert J. Marks II and Alice A. Ramos**, *The Laplace transform on time scales revisited*, *Journal of Mathematical Analysis and Applications* **332** (2007), 1291–1307 ([doi:10.1016/j.jmaa.2006.10.089](https://doi.org/10.1016/j.jmaa.2006.10.089)), built on [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) (`v0.5.0`) and Mathlib for the Archive of Formalized Time Scales (AFTS).

- **Interactive Blueprint:** https://john-m-davis-baylor.github.io/laplace-timescales-lean/blueprint/
- **API Docs:** https://john-m-davis-baylor.github.io/laplace-timescales-lean/docs/
- **Summary of corrections:** [`notes/corrections.md`](notes/corrections.md)
- **Published paper:** https://doi.org/10.1016/j.jmaa.2006.10.089 (the article itself is not reproduced here)
- **Licenses:** Code Apache-2.0 (`LICENSE`); Blueprint exposition CC-BY-4.0 (`blueprint/LICENSE`).

The standing hypotheses are those of the paper: $0\in\mathbb T$, $\sup\mathbb T=\infty$ and $0<\mu_{\min}\le\mu(t)\le\mu_{\max}$. Some printed statements fail under them. For those, Lean proves the corrected statement, and most corrections come with a checked counterexample.

## Traceability

Names are in the namespace `LaplaceRevisited.AFTS`.

| Paper | Lean declarations | Module |
| --- | --- | --- |
| Lemma 1.1, region $D$ | `lemma_1_1`, `region_descriptions` | `Section1` |
| Theorem 1.1 | `theorem_1_1` | `LaplaceAFTS` |
| Theorem 1.2 | `theorem_1_2_analytic`, `theorem_1_2_deriv`, `theorem_1_2_separated_bound`, `theorem_1_2_at_infinity` | `Properties`, `Section1` |
| Theorem 1.3 | `theorem_1_3_initial`, `theorem_1_3_final` | `Values` |
| Theorem 1.4 and contour | `theorem_1_4`, `theorem_1_4_halfPlane`, `theorem_1_4_typeII`, `contour_inversion` | `RationalResidue` |
| Theorem 1.5 | `theorem_1_5`, `theorem_1_5_of_typeII` | `Uniqueness` |
| Examples 1.1–1.4 | `example_1_1_quadratic`, `Example23.example_1_2_transform`, `MatrixExponential.triangular_transform`, `hilgerPulse_hasLaplace` | `MonomialDelay`, `Example23`, `MatrixExponential`, `OriginFunctional` |
| $\Delta$-measure (Section 1.3) | `deltaMeasure_decomposition`, `deltaMeasure_eq_zero_iff` | `Section1` |
| Definitions 2.1–2.2, Theorem 2.1 | `definition_2_1`, `theorem_2_1`, `convolution_typeII` | `RationalResidue` |
| Convolution laws | `convolution_comm_rational`, `convolution_assoc_rational` | `RationalResidue` |
| Examples 2.1–2.3 | `example_2_1_monomial` and five more, `example_2_2`, `Example23.corrected_trig` | `MonomialDelay`, `ExponentialDelay`, `TrigDelay`, `IntegralTransform`, `Example23` |
| Section 3 | `originDelta_transform`, `ImpulseSignal.delta_convolve`, `weakOriginDerivative_transform` | `OriginFunctional`, `ImpulseConvolution`, `WeakDerivatives` |
| Figures 3 and 4 | `figure_3`, `figure_4` | `Figures` |
| Section 4 | `Green.homogeneous_green_jump`, `Green.shifted_symmetry`, `Green.green_formula` | `GreenJump` |

## Structure

* `LaplaceAFTS.lean` and `LaplaceAFTS/` prove the results for the delta integral and exponential of `TimeScales`.
* `LaplaceRevisited/` holds the supporting theory of weighted series on a grid of forward jumps.
* `LaplaceRevisited.lean` imports every module.

## Build & Verification

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

All declarations compile with **0 `sorry`s** and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Citation

```bibtex
@article{davis2007laplace,
  author  = {Davis, John M. and Gravagne, Ian A. and Jackson, Billy J. and Marks II, Robert J. and Ramos, Alice A.},
  title   = {The {L}aplace transform on time scales revisited},
  journal = {Journal of Mathematical Analysis and Applications},
  year    = {2007},
  volume  = {332},
  number  = {2},
  pages   = {1291--1307},
  doi     = {10.1016/j.jmaa.2006.10.089}
}
```
