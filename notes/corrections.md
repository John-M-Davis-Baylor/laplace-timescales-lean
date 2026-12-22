# Corrections found by the formalization

This note lists, in our own words, what changes in Davis, Gravagne, Jackson, Marks and Ramos, *The Laplace transform on time scales revisited*, JMAA 332 (2007), 1291–1307, [doi:10.1016/j.jmaa.2006.10.089](https://doi.org/10.1016/j.jmaa.2006.10.089). Read it next to the published article.

Throughout, $0\in\mathbb T$, $\sup\mathbb T=\infty$ and $0<\mu_{\min}\le\mu(t)\le\mu_{\max}$, as in the paper. Statements were changed only where they are false or undefined under these assumptions. Lean names are in `LaplaceRevisited.AFTS` unless a longer name is given. The Lean theorems prove the corrected statements.

## Statements

| Place | Correction | Reason | Lean |
| --- | --- | --- | --- |
| Region $D$ (Section 1.1) | $D$ is defined by the strict inequality at $\mu_{\min}$, whether or not the graininess attains it. | A strict inequality at each point alone allows divergence. | `region_descriptions`, `LaplaceRevisited.pointwise_absolute_diverges` |
| Remarks on $D$ | $\ominus z$ lies in the Hilger circle at $t$, not in the smallest one. Decay of $e_\lambda(t,0)$ is stated for regressive $\lambda$ in the smallest circle. | With $\mu_{\min}=1$, $\mu_{\max}=3$ and $z=10$, $\ominus z$ can leave the smallest circle. | `circleMinus_mem_hilgerCircle`, `exponential_decay` |
| Theorem 1.2(2) | $F$ is bounded on each region separated from the edge of $D$, not on all of $D$. | On $\mathbb Z$, $f(t)=2^t$ has $F(z)=1/(z-1)$. | `theorem_1_2_separated_bound`, `theorem_1_2_unbounded` |
| Theorem 1.4 | $F$ is a strictly proper rational function, all its poles $z_i$ are regressive, and $c\ge1+\lvert z_i\rvert$. No integrability condition is needed. | A nonregressive pole or a small $c$ gives counterexamples, and the integrability condition excludes $1/z$. | `theorem_1_4`, `theorem_1_4_halfPlane`, `theorem_1_4_counterexample` |
| Figure 3 | The delay $\tau$ is fixed and $G$ is as in Theorem 1.4. | $e_{\ominus z}(\tau,0)$ is itself rational, so one $F$ has several forms with different classical shadows. | `figure_3`, `shadow_reverse_ambiguous` |
| Definitions 2.1, 2.2, Theorem 2.1, convolution laws | The delayed function has a transform as in Theorem 1.4, and its growth constant is chosen for the poles of that transform. | A finite residue sum cannot define the delay of $1/t!$ on $\mathbb Z$, and the growth rates of $f$ and $g$ alone do not give convergence. | `definition_2_1`, `theorem_2_1`, `convolution_comm_rational`, `convolution_assoc_rational`, `factorialSignal_transform`, `ConvolutionWitness.diverges` |
| Example 2.3 | New coefficients of $\cos_\alpha$ and $\sin_\alpha$ (below). | For $\alpha=\beta=1$ the printed value at $t=0$ is $1/2$, but the convolution is $0$. | `Example23.corrected_trig`, `Example23.origin_mismatch` |
| Section 3, $\delta_a$ | $\delta_a$ evaluates the test function $g$ at $a$. It does not act on $g^\sigma$. | If $\sigma(0)>0$, then $g^\sigma$ does not determine $g(0)$. | `shiftedTest_loses_origin`, `ImpulseSignal.delta_convolve` |
| Section 3, $\delta_0^\Delta$ | The transform is $z/(1+\mu(0)z)$, not $z$. | $(\ominus z)(0)=-z/(1+\mu(0)z)$. | `weakOriginDerivative_transform` |
| Figure 4 | The diagram is for $a\delta_0+f$ with $f$ as in Figure 3 and $\tau=0$. The vertical map fixes $\delta_0$. | A general distribution need not act on the transform kernel, which is not compactly supported. | `figure_4`, `FigureFour.pair_eq_origin` |
| Section 4, solution | For boundary data $A$, $B$, add $-[A\,p(a)\psi(t)+B\,p(\sigma(b))\varphi(t)]/c$. | The Green integral alone has zero boundary values. | `Green.green_formula` |
| Section 4, impulse | The right-hand side is the unit-area Hilger pulse at $s$, with homogeneous boundary data. | $L$ applied to the Green function is $1/\mu(s)$ at $t=s$ and $0$ elsewhere. | `Green.homogeneous_green_jump` |

In Example 2.3 put $S=\alpha^2+\beta^2$ and $m=1+(\mu\alpha)^2$. For $\alpha>0$ and real regressive $\beta$ the inverse is

$$-\Big(\frac1{2S}\int_0^t\frac{1-\beta\mu}{m}\,\Delta\tau+\frac{\beta}{S^2}\Big)\cos_\alpha(t,0)
-\Big(\frac1{2\alpha S}\int_0^t\frac{\beta+\alpha^2\mu}{m}\,\Delta\tau-\frac{\alpha^2-\beta^2}{2\alpha S^2}\Big)\sin_\alpha(t,0)
+\frac{\beta}{S^2}e_\beta(t,0).$$

## Proofs repaired

| Place | Repair | Lean |
| --- | --- | --- |
| Theorem 1.1 | The kernel ratio is largest at $\mu_{\min}$, not $\mu_{\max}$, and the bound needs one more constant factor. | `theorem_1_1` |
| Theorem 1.3 | $f$ is assumed of type II, and the limit $z\to0$ is justified. | `theorem_1_3_initial`, `theorem_1_3_final` |
| Theorem 1.4 | A direct proof replaces the diagram argument. | `theorem_1_4` |
| Theorem 1.5 | $f$ and $g$ are assumed of type II. The proof uses initial values and does not assume that inversion is one-to-one. | `theorem_1_5`, `theorem_1_5_of_typeII` |
| Definition 2.1 | The transform of the delay comes from splitting the kernel at $\sigma(\tau)$. | `definition_2_1` |
| Theorem 2.1 | The growth estimate needs $c_f\ne c_g$, an absolute value, and the kernel at $\sigma(\tau)$. | `convolution_typeII` |

## Smaller points

- Section 1.2: when $\mu_{\min}>0$, a circle around all the poles serves as the inversion contour (`contour_inversion`). For general $F$ on time scales with right-dense points we do not know of a contour. The case is not treated here.
- Section 1.3: the decomposition of the $\Delta$-measure needs measurable $E$ (`deltaMeasure_decomposition`).
- Section 3: the pulse approximating $\delta_a$ lives on $[a,a+\epsilon)$, since a right-scattered endpoint would add mass (`closedPulse_mass`). The derivative of the unit step is taken weakly (`weakStep_compact`). The shift rule is stated for $\delta_0$ only.
