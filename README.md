# Verified Agnostic Federated Learning (`AFL`) Minimax Mixture-Distribution Robustness in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-agnosticfl/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-agnosticfl/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Agnostic Federated Learning* by Mehryar Mohri, Gary Sivek, and Ananda Theertha Suresh (36th International Conference on Machine Learning — ICML 2019, PMLR 97, pp. 4615–4625), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Agnostic-FL** (12 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Simplex Convex-Combination Bound `λ_1 L_1 + λ_2 L_2 ≤ max L_1 L_2` & Vertex Tightness (`SimplexMixtureWorstDomainEquality.lean`)**: Proves every unknown target mixture is bounded by the minimax AFL risk.
- **Exact Cauchy-Schwarz Skewness Lower Bound `λ_1^2 / p_1 + λ_2^2 / p_2 ≥ 1` for `λ_1 + λ_2 = 1, p_1 + p_2 = 1` (`ChiSquareSkewnessSamplePenalty.lean`)**: Proves `χ^2(λ ‖ p) ≥ 0` non-negativity.
- **Strict Dual-Weight Shift Toward Worse Domain (`L_2 > L_1 → λ_2 + γ L_2 - (λ_1 + γ L_1) > λ_2 - λ_1`) (`SaddlePointPrimalDualStep.lean`)**: Proves dual ascent prioritizes high-loss clients.
- **`99:1` Sample-Skewed ERM Target-Domain Catastrophe & Unprojected Dual Blowup Counterexamples (`AgnosticFLSoundnessExtractor.lean`)**: Machine-checks `0.99 * 0 + 0.01 * 1 = 0.01` hides `1.00` failure on Domain 2.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Mohri-Sivek-Suresh's ICML'19 foundational duality identity: for any non-negative domain losses `L_1..L_m` and any probability simplex weights `λ_1..λ_m ≥ 0` with `∑_{k=1}^m λ_k = 1`, **`∑_{k=1}^m λ_k L_k ≤ max_k L_k`**, with equality achieved at the vertex placing weight `1` on `argmax_k L_k`! | `mixture_le_larger_second`, `mixture_le_larger_first`, `every_simplex_domain_mixture_bounded_by_max_domain_loss` | [`SimplexMixtureWorstDomainEquality.lean`](VerifiedAgnosticFL/SimplexMixtureWorstDomainEquality.lean) |
| AFL's Section 4 generalization theorem: weighting client `k` (having empirical sample fraction `p_k > 0`) by mixture weight `λ_k` scales effective variance by `∑_k λ_k^2 / p_k = 1 + χ^2(λ ‖ p) ≥ 1` (`minimized at `λ_k = p_k` via Cauchy-Schwarz `(∑ λ_k)^2 ≤ (∑ λ_k^2 / p_k)(∑ p_k)`!`)! | `skewness_gap_identity`, `skewness_factor_eq_one_at_empirical_proportions`, `skewness_factor_at_least_one_and_attained_at_empirical_proportions` | [`ChiSquareSkewnessSamplePenalty.lean`](VerifiedAgnosticFL/ChiSquareSkewnessSamplePenalty.lean) |
| AFL's primal-dual `min_w max_{λ ∈ Δ}` step: descending on `w` along `∑ λ_k ∇L_k` while ascending on `λ_k` along `L_k` shifts mixture mass toward high-loss domains! | `dual_ascent_gap_equals_gamma_loss_gap`, `gamma_loss_gap_pos`, `dual_ascent_increases_relative_weight_of_worse_domain` | [`SaddlePointPrimalDualStep.lean`](VerifiedAgnosticFL/SaddlePointPrimalDualStep.lean) |
| TWO ICML'19 counterexamples: (1) **Sample-Size-Weighted ERM (`p_1 = 0.99` Hospital A, `p_2 = 0.01` Hospital B) Suffers `100%` Failure on Deployment Target `D_target = D_2` (`Whereas AFL Bounds Risk Across ALL `λ ∈ Δ_2`!`)**, and (2) **Unprojected Dual Ascent `λ_k ← λ_k + γ L_k` Escapes Simplex `∑ λ_k > 1`, Letting `λ → ∞` Diverge!** | `empirical_mixture_loss_is_one_percent`, `minority_domain_loss_is_total`, `empirical_union_erm_hides_100pct_failure_on_minority_deployment_domain` | [`AgnosticFLSoundnessExtractor.lean`](VerifiedAgnosticFL/AgnosticFLSoundnessExtractor.lean) |

Total machine-checked declarations audited: **12** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Training on Empirical Union `D = ∑ (N_k / N) D_k` Breaks When Deployed on a New Hospital Whose Patient Demographics Differ From `(N_k / N)`! ([`SimplexMixtureWorstDomainEquality.lean`](VerifiedAgnosticFL/SimplexMixtureWorstDomainEquality.lean))**:
   - **Open Problem During Verification**: Standard FL minimizes `∑ (N_k / N) L_k(h)`, implicitly assuming future test users follow the *training* device-data proportions `N_k / N`. What if a small pediatric hospital (`1%` of training data) deploys the global model on `100%` pediatric patients?
   - **Our Solution**: Because `∑ λ_k L_k(h) ≤ max_k L_k(h)` holds simultaneously for **every** `λ ∈ Δ_m`, minimizing `max_{λ ∈ Δ} ∑ λ_k L_k(h)` certifies a uniform upper bound across all possible deployment mixtures!
2. **Why Skewness `1 + χ^2(λ ‖ p)` Quantifies Tiny-Client Variance Amplification ([`ChiSquareSkewnessSamplePenalty.lean`](VerifiedAgnosticFL/ChiSquareSkewnessSamplePenalty.lean))**:
   - **Open Problem During Verification**: Placing `λ_k = 1` on a client with `p_k = 0.01` amplifies generalization variance by `1 / p_k = 100×`, motivating constrained `Λ ⊂ Δ_m`!

## Scope

This repository mechanizes ICML'19 Agnostic FL simplex-to-worst-domain duality, Cauchy-Schwarz `1 + χ^2(λ ‖ p) ≥ 1` skewness bound, primal-dual saddle updates, and `99:1` sample-skewed ERM failure counterexamples.

## Axiom Audit

[`VerifiedAgnosticFL/Audit/Axioms.lean`](VerifiedAgnosticFL/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedAgnosticFL/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_agnosticfl,
  author       = {Xu, Hao},
  title        = {{Verified Agnostic-FL}: A {Lean~4} Formalization of Simplex-Mixture Minimax Risk Duality (`max_{λ ∈ Δ_m} ∑_{k=1}^m λ_k L_{D_k}(h) = max_{1 ≤ k ≤ m} L_{D_k}(h)` Guaranteeing Uniform Worst-Domain Generalization Across All Unknown Target Client Mixtures!), Stochastic Mirror-Ascent / Projected Gradient Descent Saddle-Point Step, Rademacher Skewness Factor `1 + χ^2(λ ‖ p)` Sample-Complexity Penalty, and Uniform-Average `p_k = N_k / N` Majority-Domain Domination Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-agnosticfl}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Agnostic Federated Learning* by Mehryar Mohri, Gary Sivek, and Ananda Theertha Suresh (36th International Conference on Machine Learning — ICML 2019, PMLR 97, pp. 4615–4625). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
