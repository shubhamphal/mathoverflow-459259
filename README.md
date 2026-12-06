# Division Values of Jacobian Elliptic Functions as Rational Functions of Zero-Argument Theta Constants

Lean 4 and Mathlib formalization resolving
[MathOverflow Question 459259](https://mathoverflow.net/questions/459259) posed by Nomas2 (November
27, 2023) and the companion level-`3` parity question raised by Gerald Edgar, accompanied by a
self-contained 22-page AMS paper
([`paper/mathoverflow_459259.pdf`](paper/mathoverflow_459259.pdf)).

## Mathematical Summary

For an elliptic modulus `k in (0, 1)` with complete elliptic integral `K(k)` (`ellipticK k`),
elliptic nome `q(k) = exp(-pi * K(sqrt(1 - k^2)) / K(k))` (`ellipticNome k`), and zero-argument
Jacobi theta constants `theta_00`, `theta_01`, `theta_10` (`thetaNull00`, `thetaNull01`,
`thetaNull10`), we determine completely when a rational division value `g(a * K(k) / b; k)` of any
of the twelve Glaisher-Jacobi elliptic functions (`JacobiFunc`) is a rational function of
zero-argument theta constants on `(0, 1)`. All definitions and proofs in `Mathoverflow459259.lean`
are built from the single Mathlib import
`Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable`, compile with zero `sorry` declarations,
and depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`:

1. **Level-`3`, level-`5`, and companion closed-form identities (Theorems 1.1--1.2).** From the
   Jacobi triple product, cyclotomic Euler-product factorizations, Riemann's theta addition
   relations, Landen's doubling identities, and `tau |-> tau + 1` nome-sign transport, we prove all
   eight level-`3` and level-`5` rational thetanull identities displayed in MathOverflow 459259
   (`level_three_and_five_thetanull_identities`) together with sixteen positive-denominator
   companion formulas for `sn`, `cn`, `dn`, and `sc` at levels `2`, `3`, `4`, and `5`
   (`companion_division_value_identities`), and constructive elliptic-addition closures at levels
   `6` and `12`.
2. **Complete twelve-function classification and negative resolution (Theorems 1.3--1.4).** Via
   square-diagonal theta transformations (proved by Gauss-sum reindexing without quadratic
   reciprocity), homogeneous Vandermonde weight separation, and Chinese remainder lifting, for every
   non-pole coprime `(a, b)` with `b >= 1`, everywhere-regular rationality over
   `Q(sqrt 2, sqrt 3, sqrt 5)` in `{theta_00(q^d), theta_01(q^d) : d > 0}` is equivalent to complex
   rationality in `{theta_00(q^s), theta_01(q^s), theta_10(q^s) : s in Q, s > 0}` and holds iff
   `b in {1, 2, 3, 6}` or (`b = 5`, `Odd a`) for `{sn, ns, sd, ds}`; `b in {1, 2, 3, 6}` or
   (`b = 5`, `Even a`) for `{cn, nc, cd, dc}`; `b in {1, 2, 3, 4, 5, 6, 12}` for `{dn, nd}`; and
   `b in {1, 2, 3, 4, 6, 12}` for `{sc, cs}` (`thetanull_rational_jacobi_iff`). In particular,
   every prime `b >= 7` fails for all twelve functions (`not_thetanull_rational_prime_ge_seven`),
   disproving both the odd-prime-denominator claim (`not_thetanull_rational_all_odd_primes`) and the
   all-rationals claim (`not_thetanull_rational_all_rationals`), with thirteen explicit failures
   recorded in `non_thetanull_rational_witnesses`.
3. **Minimal real coefficient subfields, `Q`-rationality, higher powers, and algebraicity (Theorems
   1.5--1.6).** Over any subfield `F <= R`, `g(a * K(k) / b; k)` is `F`-thetanull-rational iff
   `(g, a, b)` is admissible and `g.minCoeffField a b <= F` (`thetanull_rational_over_subfield_iff`),
   spanning the five distinct fields `Q`, `Q(sqrt 2)`, `Q(sqrt 3)`, `Q(sqrt 5)`, and
   `Q(sqrt 2, sqrt 3)` (`min_coeff_fields_distinct`), yielding the `Q`-rational criterion
   (`thetanull_rational_over_rat_iff`) and settling Gerald Edgar's level-`3` parity question in
   contrast to the non-removable level-`5` modular split (`level_three_and_five_parity_dichotomy`).
   For every `n >= 1`, `g(a * K(k) / b; k)^n` is thetanull-rational iff (`Odd n` and admissible) or
   (`Even n` and `b in {1, 2, 3, 4, 5, 6, 12}`) (`thetanull_rational_pow_iff`,
   `quadratic_thetanull_division_values`), while every non-pole division value is algebraic over
   `Z[theta_00(q(k)), theta_01(q(k))]` (`division_value_algebraic_over_int_thetanulls`).

## Main Declarations

| Declaration | Source | Paper | Description |
| :--- | :--- | :--- | :--- |
| `Mathoverflow459259.thetaNull00` | [`Mathoverflow459259.lean#L11`](Mathoverflow459259.lean#L11) | Section 1.1, Eq. (3) | Zero-argument theta constant `theta_00(w)` |
| `Mathoverflow459259.thetaNull01` | [`Mathoverflow459259.lean#L16`](Mathoverflow459259.lean#L16) | Section 1.1, Eq. (4) | Zero-argument theta constant `theta_01(w)` |
| `Mathoverflow459259.thetaNull10` | [`Mathoverflow459259.lean#L21`](Mathoverflow459259.lean#L21) | Section 1.1, Eq. (5) | Third zero-argument theta constant `theta_10(w)` |
| `Mathoverflow459259.ellipticF` | [`Mathoverflow459259.lean#L26`](Mathoverflow459259.lean#L26) | Section 1.1, Eq. (1) | Incomplete elliptic integral of the first kind `F(phi, k)` |
| `Mathoverflow459259.ellipticK` | [`Mathoverflow459259.lean#L31`](Mathoverflow459259.lean#L31) | Section 1.1, Eq. (1) | Complete elliptic integral `K(k) = F(pi / 2, k)` |
| `Mathoverflow459259.ellipticNome` | [`Mathoverflow459259.lean#L35`](Mathoverflow459259.lean#L35) | Section 1.1, Eq. (1) | Elliptic nome `q(k) = exp(-pi * K(sqrt(1 - k^2)) / K(k))` |
| `Mathoverflow459259.jacobiAm` | [`Mathoverflow459259.lean#L39`](Mathoverflow459259.lean#L39) | Section 1.1 | Jacobi amplitude `am(u; k) = sInf {phi | u <= F(phi, k)}` |
| `Mathoverflow459259.jacobiSn` | [`Mathoverflow459259.lean#L43`](Mathoverflow459259.lean#L43) | Section 1.1, Eq. (2) | Jacobian elliptic sine `sn(u; k) = sin(am(u; k))` |
| `Mathoverflow459259.jacobiCn` | [`Mathoverflow459259.lean#L47`](Mathoverflow459259.lean#L47) | Section 1.1, Eq. (2) | Jacobian elliptic cosine `cn(u; k) = cos(am(u; k))` |
| `Mathoverflow459259.jacobiDn` | [`Mathoverflow459259.lean#L51`](Mathoverflow459259.lean#L51) | Section 1.1, Eq. (2) | Jacobian delta amplitude `dn(u; k) = sqrt(1 - k^2 * sn(u; k)^2)` |
| `Mathoverflow459259.jacobiSc` | [`Mathoverflow459259.lean#L55`](Mathoverflow459259.lean#L55) | Section 1.1, Eq. (2) | Jacobian elliptic tangent `sc(u; k) = sn(u; k) / cn(u; k)` |
| `Mathoverflow459259.JacobiFunc` | [`Mathoverflow459259.lean#L60`](Mathoverflow459259.lean#L60) | Section 1.1 | Enumeration of all twelve Glaisher-Jacobi elliptic functions |
| `Mathoverflow459259.JacobiFunc.eval` | [`Mathoverflow459259.lean#L75`](Mathoverflow459259.lean#L75) | Section 1.1 | Evaluation map `(g, u, k) |-> g(u; k)` across all twelve functions |
| `Mathoverflow459259.JacobiFunc.HasNoPole` | [`Mathoverflow459259.lean#L92`](Mathoverflow459259.lean#L92) | Section 1.2 | Real non-pole predicate at `a * K(k) / b` |
| `Mathoverflow459259.IsAdmissibleSn` | [`Mathoverflow459259.lean#L103`](Mathoverflow459259.lean#L103) | Table 1 | Admissibility for `{sn, ns, sd, ds}` |
| `Mathoverflow459259.IsAdmissibleCn` | [`Mathoverflow459259.lean#L108`](Mathoverflow459259.lean#L108) | Table 1 | Admissibility for `{cn, nc, cd, dc}` |
| `Mathoverflow459259.IsAdmissibleDn` | [`Mathoverflow459259.lean#L113`](Mathoverflow459259.lean#L113) | Table 1 | Admissibility for `{dn, nd}` and even powers (`b in {1,2,3,4,5,6,12}`) |
| `Mathoverflow459259.IsAdmissibleSc` | [`Mathoverflow459259.lean#L118`](Mathoverflow459259.lean#L118) | Table 1 | Admissibility for `{sc, cs}` (`b in {1,2,3,4,6,12}`) |
| `Mathoverflow459259.JacobiFunc.IsAdmissible` | [`Mathoverflow459259.lean#L123`](Mathoverflow459259.lean#L123) | Table 1 | Unified admissibility over `R` and `C` |
| `Mathoverflow459259.JacobiFunc.IsRatAdmissible` | [`Mathoverflow459259.lean#L139`](Mathoverflow459259.lean#L139) | Table 1 | Unified `Q`-coefficient admissibility predicate |
| `Mathoverflow459259.realQuadField` | [`Mathoverflow459259.lean#L154`](Mathoverflow459259.lean#L154) | Section 1.3 | Real quadratic subfield `Q(sqrt d) <= R` |
| `Mathoverflow459259.realBiquadField23` | [`Mathoverflow459259.lean#L158`](Mathoverflow459259.lean#L158) | Section 1.3 | Real biquadratic subfield `Q(sqrt 2, sqrt 3) <= R` |
| `Mathoverflow459259.realTriquadField235` | [`Mathoverflow459259.lean#L163`](Mathoverflow459259.lean#L163) | Section 1.3 | Universal triquadratic subfield `Q(sqrt 2, sqrt 3, sqrt 5) <= R` |
| `Mathoverflow459259.JacobiFunc.minCoeffField` | [`Mathoverflow459259.lean#L169`](Mathoverflow459259.lean#L169) | Table 1 | Minimal real coefficient subfield `K_min(g, a / b)` |
| `Mathoverflow459259.thetanullVec` | [`Mathoverflow459259.lean#L197`](Mathoverflow459259.lean#L197) | Section 1.2, Eq. (10) | Integer-nome evaluation vector `(theta_00(q^{d_j}), theta_01(q^{d_j}))` |
| `Mathoverflow459259.IsThetanullRationalOverPos` | [`Mathoverflow459259.lean#L205`](Mathoverflow459259.lean#L205) | Section 1.2 | Everywhere-regular `F`-thetanull-rationality |
| `Mathoverflow459259.IsThetanullRationalOver` | [`Mathoverflow459259.lean#L216`](Mathoverflow459259.lean#L216) | Section 1.2 | Field-level `F`-thetanull-rationality |
| `Mathoverflow459259.IsThetanullRationalPos` | [`Mathoverflow459259.lean#L227`](Mathoverflow459259.lean#L227) | Section 1.2 | Everywhere-regular real thetanull-rationality |
| `Mathoverflow459259.IsThetanullRational` | [`Mathoverflow459259.lean#L236`](Mathoverflow459259.lean#L236) | Section 1.2 | Field-level real thetanull-rationality |
| `Mathoverflow459259.fracThetanullVec` | [`Mathoverflow459259.lean#L247`](Mathoverflow459259.lean#L247) | Section 1.2, Eq. (11) | Complex rational-nome evaluation vector across all three thetanulls |
| `Mathoverflow459259.IsComplexFractionalThetanullRational` | [`Mathoverflow459259.lean#L258`](Mathoverflow459259.lean#L258) | Section 1.2 | Extended complex fractional-nome thetanull-rationality |
| `Mathoverflow459259.level_three_and_five_thetanull_identities` | [`Mathoverflow459259.lean#L7993`](Mathoverflow459259.lean#L7993) | Theorem 1.1 | All eight level-`3` and level-`5` identities of MO 459259 |
| `Mathoverflow459259.companion_division_value_identities` | [`Mathoverflow459259.lean#L8019`](Mathoverflow459259.lean#L8019) | Theorem 1.2 | Sixteen companion identities at levels `2`, `3`, `4`, and `5` |
| `Mathoverflow459259.thetanull_rational_jacobi_iff` | [`Mathoverflow459259.lean#L8077`](Mathoverflow459259.lean#L8077) | Theorem 1.3 | Complete twelve-function classification across all four regimes |
| `Mathoverflow459259.thetanull_rational_sn_iff` | [`Mathoverflow459259.lean#L8099`](Mathoverflow459259.lean#L8099) | Theorem 1.3 | Exact criterion for `sn(a * K(k) / b; k)` over `R` and `C` |
| `Mathoverflow459259.thetanull_rational_cn_iff` | [`Mathoverflow459259.lean#L8111`](Mathoverflow459259.lean#L8111) | Theorem 1.3 | Exact criterion for `cn(a * K(k) / b; k)` over `R` and `C` |
| `Mathoverflow459259.thetanull_rational_dn_iff` | [`Mathoverflow459259.lean#L8123`](Mathoverflow459259.lean#L8123) | Theorem 1.3 | Exact criterion for `dn(a * K(k) / b; k)` over `R` and `C` |
| `Mathoverflow459259.thetanull_rational_sc_iff` | [`Mathoverflow459259.lean#L8135`](Mathoverflow459259.lean#L8135) | Theorem 1.3 | Exact criterion for non-pole `sc(a * K(k) / b; k)` over `R` and `C` |
| `Mathoverflow459259.not_thetanull_rational_prime_ge_seven` | [`Mathoverflow459259.lean#L8148`](Mathoverflow459259.lean#L8148) | Theorem 1.4 | Universal failure over `C` and `R` for all primes `b >= 7` |
| `Mathoverflow459259.not_thetanull_rational_all_odd_primes` | [`Mathoverflow459259.lean#L8173`](Mathoverflow459259.lean#L8173) | Theorem 1.4 | Disproof of the odd-prime-denominator statement for `sn` |
| `Mathoverflow459259.not_thetanull_rational_all_rationals` | [`Mathoverflow459259.lean#L8186`](Mathoverflow459259.lean#L8186) | Theorem 1.4 | Disproof of the general rational-division statement over `C` and `R` |
| `Mathoverflow459259.non_thetanull_rational_witnesses` | [`Mathoverflow459259.lean#L8208`](Mathoverflow459259.lean#L8208) | Theorem 1.4 | Thirteen explicit failures over `C` at levels `4` through `15` |
| `Mathoverflow459259.thetanull_rational_over_subfield_iff` | [`Mathoverflow459259.lean#L8258`](Mathoverflow459259.lean#L8258) | Theorem 1.5 | Exact minimal coefficient subfield criterion over any `F <= R` |
| `Mathoverflow459259.min_coeff_fields_distinct` | [`Mathoverflow459259.lean#L8282`](Mathoverflow459259.lean#L8282) | Theorem 1.5 | Strict inclusions and distinctness of all five minimal fields |
| `Mathoverflow459259.thetanull_rational_over_rat_iff` | [`Mathoverflow459259.lean#L8302`](Mathoverflow459259.lean#L8302) | Theorem 1.5 | Complete `Q`-coefficient classification across all twelve functions |
| `Mathoverflow459259.level_three_and_five_parity_dichotomy` | [`Mathoverflow459259.lean#L8336`](Mathoverflow459259.lean#L8336) | Theorem 1.5 | Level-`3` (Gerald Edgar) and level-`5` parity dichotomies |
| `Mathoverflow459259.thetanull_rational_pow_iff` | [`Mathoverflow459259.lean#L8402`](Mathoverflow459259.lean#L8402) | Theorem 1.6(1) | Exact `n`-th power criterion for all `n >= 1` |
| `Mathoverflow459259.quadratic_thetanull_division_values` | [`Mathoverflow459259.lean#L8431`](Mathoverflow459259.lean#L8431) | Theorem 1.6(1) | Seven strictly quadratic division values at levels `4`, `5`, and `12` |
| `Mathoverflow459259.division_value_algebraic_over_int_thetanulls` | [`Mathoverflow459259.lean#L8483`](Mathoverflow459259.lean#L8483) | Theorem 1.6(2) | Universal algebraicity over `Z[theta_00(q(k)), theta_01(q(k))]` |

## Repository Layout

- `Mathoverflow459259.lean` -- standalone Lean 4 entry point (31 public definitions/inductive types
  and 18 exported theorems, 8,497 lines over 1 Mathlib import).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 18 exported theorems.
- `paper/mathoverflow_459259.tex`, `paper/mathoverflow_459259.pdf` -- self-contained 22-page AMS
  paper aligned 1-to-1 with all 49 public declarations of `Mathoverflow459259.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
./scripts/verify-comparator.sh
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
