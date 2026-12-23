# Lean 4 Mathematical Formalization of Epidemiologic Causal Sensitivity Bounds: Cornfield–Ding–VanderWeele E-Values, Simpson Reversal, Misclassification Attenuation, and Manski Partial Identification

[![Verify Lean 4](https://github.com/sntntHb/epi-causal-sensitivity-bounds-lean4/actions/workflows/verify-lean4.yml/badge.svg)](https://github.com/sntntHb/epi-causal-sensitivity-bounds-lean4/actions/workflows/verify-lean4.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25557975.svg)](https://doi.org/10.5281/zenodo.25557975)

Standalone, zero-import **Lean 4** (`leanprover/lean4:v4.36.0`, `Init`-only) formalization of classical mathematical theorems in **epidemiologic causal inference and sensitivity analysis**.

## Formalized Theorem Families (`CausalSensitivityBounds.lean`)

1. **Unmeasured Confounding & E-Values (Cornfield 1959; Ding & VanderWeele 2016; VanderWeele & Ding 2017)**
   - Exact algebraic gap identity & sharp upper bound `confoundingBias p0 p1 r ≤ dingVanderWeeleBound (p1 / p0) r` with equality iff `p1 = 1`
   - Strict bivariate monotonicity & Cornfield strict necessary bounds (`RR_obs < RR_EU ∧ RR_obs < RR_UD`)
   - Algebraic E-value uniqueness (`evalue_unique`), sharp universal linear sandwich (`2·RR - 1 < E < 2·RR`), and min-max optimality (`evalue_minmax_optimality`)
2. **Simpson's Paradox (Simpson 1951)**
   - Pooled-rate strict internality, exact cross-product reversal criterion (`simpson_reversal_exact_iff`), and no-reversal theorem under balanced stratum allocation (`simpson_no_reversal_equal_allocation`)
3. **Non-Differential Exposure Misclassification (Bross 1954; Copeland et al. 1977)**
   - Exact Bayes risk-difference factorization (`nondiff_bayes_risk_diff_identity`)
   - Positive-semidefinite denominator-gap decomposition (`attenuation_denominator_gap_identity`)
   - Strict attenuation toward the null for `Se + Sp > 1` (`nondiff_misclassification_strict_attenuation`) and sign reversal for `Se + Sp < 1` (`nondiff_misclassification_sign_flip`)
4. **Partial Identification & IPW Positivity (Manski 1990; Horvitz & Thompson 1952)**
   - Sharp worst-case ATE bounds under missing outcomes (`manski_sharp_ate_bounds`), exact identification width `(1 - p1) + (1 - p0)`, and sign-identification iff
   - IPW variance inflation floor `1/e + 1/(1-e) = 1/(e(1-e)) ≥ 4` (equality iff `e = 1/2`) and positivity-violation blowup (`ipw_positivity_blowup`)
5. **Exact Rational (`RatQ`) Witnesses**
   - `RR = 9/5 ↦ E = 3`, `RR = 4/3 ↦ E = 2`, Cornfield `RR = 9` smoking magnitude (`B(8,8) = 64/15 < 9 < 324/35 = B(18,18)`), explicit Simpson reversal cohort (`44/100 < 62/100`), misclassification attenuation factor `70/99`, Manski `[1/5, 3/5]`, and IPW `e = 1/2, 1/10`.

## Scope & Limitations

This repository is a **mathematical model formalization** of theoretical theorems in causal inference and epidemiologic sensitivity analysis. The machine-checked Lean 4 proofs establish exact algebraic and order-theoretic properties of the formal statistical models themselves and **do not claim to resolve empirical, clinical, or observational-study questions**.

## Verification
```bash
lean -o CausalSensitivityBounds.olean CausalSensitivityBounds.lean
python3 verify_all.py
```

## References
- Cornfield, J. et al. (1959). *Smoking and lung cancer: recent evidence and a discussion of some questions*. JNCI, 22(1):173–203.
- Ding, P. & VanderWeele, T. J. (2016). *Sensitivity analysis without assumptions*. Epidemiology, 27(3):368–377. `doi:10.1097/EDE.0000000000000457`
- VanderWeele, T. J. & Ding, P. (2017). *Sensitivity analysis in observational research: introducing the E-value*. Annals of Internal Medicine, 167(4):268–274. `doi:10.7326/M16-2607`
- Simpson, E. H. (1951). *The interpretation of interaction in contingency tables*. JRSS-B, 13(2):238–241.
- Copeland, K. T. et al. (1977). *Bias due to misclassification in the estimation of relative risk*. American Journal of Epidemiology, 105(5):488–495. `doi:10.1093/oxfordjournals.aje.a112408`
- Manski, C. F. (1990). *Nonparametric bounds on treatment effects*. American Economic Review, 80(2):319–323.
- Horvitz, D. G. & Thompson, D. J. (1952). *A generalization of sampling without replacement from a finite universe*. JASA, 47(260):663–685.

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25557975`](https://doi.org/10.5281/zenodo.25557975)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25557974`](https://doi.org/10.5281/zenodo.25557974)
