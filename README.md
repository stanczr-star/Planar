[![Planar — a stellar density profile rising above a plane of blue contours. Open page 13 of the paper.](./planar.png)](https://arxiv.org/pdf/2612.34768#page=13)

# The planar Michie–King evolution below critical mass

**Robert Stańczy and Dorota Bors** · [arXiv:2612.34768](https://arxiv.org/abs/2612.34768) · 21 December 2026

**[Lean formalization · PDF, page 13](https://arxiv.org/pdf/2612.34768#page=13)** · [Same paragraph in HTML](https://arxiv.org/html/2612.34768v1#S8.SS0.SSS0.Px3) · [Full paper](https://arxiv.org/pdf/2612.34768)

[![Verify Michie-King evolution](https://github.com/stanczr-star/Planar/actions/workflows/verify.yml/badge.svg)](https://github.com/stanczr-star/Planar/actions/workflows/verify.yml)  Lean 4.24.0 · mathlib v4.24.0 · [244 audited results](./verification/axioms.txt)

The paper extends the global existence result announced in [Theorem 7.1 of Bors and Stańczy (2021)](https://doi.org/10.1007/s00220-021-03981-8) to a second transport law. Below the critical mass $8\pi\theta$, it proves boundedness, uniqueness and strong convergence of the parabolic approximation for both laws.

**Planar** is the partial Lean 4 formalization cited in [reference 11](https://arxiv.org/html/2612.34768v1#bib.bib11). It verifies the pressure law, selected entropy estimates and steps in the uniqueness and convergence proofs. The construction of approximate solutions and the required compactness estimates remain hypotheses.

## What to inspect first

- **At vacuum.** `Pressure.P_vacuum` computes $\lim_{z\downarrow 0}P(z)/(z\sqrt z)=2/(3\sqrt a)$ from the two kinetic moments.
- **At the mass threshold.** `Entropy.coercivity` gives the coefficient $\theta-M/(8\pi)$ from the stated integrated Moser–Trudinger bound. The proof of positivity below $8\pi\theta$ is independent of any PDE existence claim.
- **At positive density.** `Second.entropy_second` differentiates the actual integral twice and obtains $L_\varepsilon''=1/D_\varepsilon$ for $0<s<K$ and $\varepsilon\ge0$. The separate continuity and convergence results cover $s=0$.
- **For the second transport law.** `Secant.mobility_secant` gives an explicit global constant in the inequality used in Section 6. With $A'=D$ and $m(s)=sr(s)$, the result for all $x,y\ge0$ is

$$
|m(y)-m(x)|^2\leq \frac{9}{4\theta}(y-x)(A(y)-A(x)).
$$

All names start with `MichieKing.`. The two laws are `Law.unit` for $N=1$ and `Law.slope` for $N=r$, with $r(s)=P'(s/\theta)$. Open [`Guide.lean`](./Guide.lean) for the main declarations or read [`verification/statements.txt`](./verification/statements.txt) for their types and hypotheses.

## Correspondence with the paper

| Paper | Lean modules | What the formal result establishes | Inputs still supplied by the analysis |
|---|---|---|---|
| §2 | Pressure, Entropy | Kinetic moments and inverse, pressure derivatives, low- and high-density limits, quadratic support of $F$, entropy duality, coercivity and tail bounds | Integrated Moser–Trudinger inequality, integrability and the Green operator interpretation. Concentration at critical mass is outside the proof. |
| §3 | Coefficients, Balance | The two laws, ellipticity, entropy ratios and removal of the regularization in the energy test, including integrability of the limiting dissipation | Construction of approximate solutions, admissibility of tests, chain rules and convergence of endpoint energies |
| §4 | L2Estimate, Iteration | Tail absorption, integrating factor estimate, dyadic iteration and an almost-everywhere bound $k+\sqrt{BC8^8}$ for the truncated-density argument | Spatial interpolation and drift estimates, tested differential inequalities, time regularity and comparison bounds |
| §5 | SecondEntropy, Primitive | Curvature and normalization, joint continuity up to vacuum, uniform convergence on bounded intervals and convergence of endpoint integrals | The PDE test producing the second entropy identity |
| §5.1 | WeakLimit, Cylinder | Construction of a subsequence and a weak gradient limit, passage to the weak equation on a finite cylinder as $\varepsilon,\tau\to0$ independently | Approximate balances, density precompactness, uniform bounds, the bounded Dirichlet map and dense gradient tests |
| §5.2 | Boundary | Domination of the regularized source by the limiting source in absolute value, integrability and passage to the tested identity | Weighted gradient estimates, the regularized tests and convergence of the time terms |
| §6 | Uniqueness, Secant | The Yudovich power argument for $N=1$ and the mobility estimate and Gronwall argument for $N=r$ force the difference energy to vanish | Neumann inverse energy law, spatial integrations by parts, elliptic and boundary estimates, and recovery of equality of densities |
| §7 | Strong, Dissipation, Tangent, Gradient | Weak–strong pairings, identification of the normalized flux on positive mobility, energy convergence at moving times, and strong density-gradient convergence | Weak convergence and trace hypotheses, compact Green maps and energy identities at the required levels |
| §8 | Omega | Selection of times of small dissipation, compactness and connectedness of the limit set, and convergence for isolated equilibria | Compactness of comparison profiles, identification of stationary limits and the stated time-window estimates |

### Scope of the existence result

`Cylinder.exists_limit` is the main conditional existence result. Its input includes a sequence of approximate solutions whose densities have compact closure in space-time $L^2$. The conclusion provides a subsequence, a limit density, a weak limit of its gradients, strong convergence of the potential gradients and the limiting equation for every test in the chosen family. The gradient limit is constructed using density of the tests and Hilbert space duality.

The project does not build the regularized parabolic solutions on a smooth planar domain, prove the compact embedding and Aubin–Lions step, or construct the global trajectory from finite cylinders. Those issues prevent an end-to-end Lean proof of Theorems 1–3. The audit checks proof dependencies. All hypotheses displayed in each theorem remain necessary inputs to that theorem as stated.

## Reproduce the checks

Use a shell with Git, Elan, Bash and Python 3.10 or later. In the extracted project directory run

```bash
lake exe cache get
bash scripts/verify.sh
```

The first command fetches the pinned dependencies and mathlib cache. The script runs the Lake build, checks `Audit.lean` against the public theorem list, rejects unexpected axioms, regenerates the single-file edition, and compiles it. To inspect just the core library and selected signatures, run

```bash
lake build
lake env lean Guide.lean
```

The verification script also assembles the proofs in `.lake/Michie_King_evolution.lean` and checks that this single file compiles in the same mathlib environment.

## Verification record

The local build checked 18 proof modules and the aggregate import. All 244 public theorems and lemmas passed the axiom audit. The only dependencies reported were `propext`, `Classical.choice` and `Quot.sound`. The proof sources contain no `sorry`, `admit` or custom axiom declarations. The single-file edition compiled separately.

The local build used unpacked source archives and the mathlib binary cache, with Lake path overrides for the dependency directories. The portable manifest records the Git revisions. [GitHub Actions run 1](https://github.com/stanczr-star/Planar/actions/runs/50807250892) passed on commit [`f223c7e`](https://github.com/stanczr-star/Planar/commit/f223c7e4c1b51c04f763909f8fed7459256141f1).

- [`verification/build.log`](./verification/build.log) records the build and verification results.
- [`verification/axioms.txt`](./verification/axioms.txt) gives the dependencies of each public result.
- [`verification/statements.txt`](./verification/statements.txt) shows the selected theorem signatures.
- [`SHA256SUMS`](./SHA256SUMS) records the checksums of the files in the distribution.

The pre-submission source used for the original correspondence was `Michie_King_evolution.tex`, SHA-256 `1399e0a6905d602f6c8b5a34c047836c521f4e4051d1ef8da99fe463676b563b`. The single-file edition has SHA-256 `5fd069b7bb14744252b3a9da3ea9f105c0e5845010e8332f1d97516dc3f1413f`.
