# GRH consequences in Lean 4: small character non-residues and the least quadratic non-residue

A Lean 4 / Mathlib formalization of classical consequences of the **Generalized Riemann Hypothesis
(GRH) for Dirichlet L-functions**, in the style of Ankeny (1952). The hypothesis is stated
*word for word* as the main theorem of the Lean proof of GRH by Levent Alpöge (2026), so the
results become unconditional when combined with that proof.

**Author:** Vladislav Vladimirovich Ivanov (Иванов Владислав Владимирович).

**Paper:** [paper/paper.pdf](paper/paper.pdf) (Russian, with an English abstract) ·
[paper/paper-en.pdf](paper/paper-en.pdf) (short English version). LaTeX sources are next to the PDFs.

**Status:** about 1,300 lines of Lean, **no `sorry`**. Every theorem uses only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. Toolchain `leanprover/lean4:v4.37.0-rc1`.
Mathlib is pinned to `31ce06ea`, the same commit as the GRH formalization.

## Main results

Throughout, `GRH` is `DirichletLNonvanishingRightOfHalf`: `L(χ, s) ≠ 0` for `Re s > 1/2`, for every
Dirichlet character `χ`, except at the pole `s = 1` of the trivial character.

| Lean name | Statement (under GRH) |
|---|---|
| `GRHConsequences.exists_nonresidue_le` | For every `ε > 0` there is `C` such that every nontrivial Dirichlet character `χ` mod `q` has some `n ≤ C (log(q+1))^(2+ε)`, coprime to `q`, with `χ(n) ≠ 1`. |
| `GRHConsequences.exists_quadratic_nonresidue_le` | For every `ε > 0` there is `C` such that every odd prime `p` has a quadratic non-residue `n ≤ C (log p)^(2+ε)`. This implies Vinogradov's conjecture `n(p) = O(p^ε)`. |
| `GRHConsequences.norm_sum_twist_vonMangoldt_le` | `‖∑ₙ χ(n) Λ(n) log⁺(x/n)‖ ≤ C_δ · x^(1/2+δ) · log(2(q+1))` for nontrivial `χ` and `x ≥ 1`. |
| `GRHConsequences.norm_logDeriv_LFunction_le` | `‖L'/L(χ, s)‖ ≤ 320/δ² · log(2(q+1)(|Im s|+4))` for `Re s ≥ 1/2 + δ` and `0 < δ ≤ 1`. |

These hold without GRH:

| Lean name | Statement |
|---|---|
| `GRHConsequences.norm_LFunction_le` | `‖L(χ, s)‖ ≤ (q+1)‖s‖ / Re s` for nontrivial `χ` and `Re s > 0`. |
| `GRHConsequences.perron_one_div_sq` | Perron's formula for the kernel `1/s²`: `(1/2π) ∫ y^(2+it)/(2+it)² dt = log⁺ y`. |
| `GRHConsequences.integral_vertical_eq_of_strip` | A vertical line of integration can be moved across a strip where the function is holomorphic and decays. |

## Unconditional versions

`unconditional/Unconditional.lean` applies the theorems above to
`LFunction_ne_zero_of_half_lt_re` from
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `f38b363`). This gives:

```lean
theorem exists_quadratic_nonresidue_le_unconditional {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ C * Real.log p ^ (2 + ε) ∧ legendreSym p n = -1
```

The statements were compared with `diff` and are identical. We checked by type-checking that the
upstream statement can be passed to our theorems. Building `unconditional/` also requires building
the 300,000-line GRH formalization, or fetching its cache with `lake exe cache get` in that
repository. We have not done that build ourselves.

**Caveat.** The GRH formalization has been accepted by Lean's kernel and by several independent
checkers. As of December 2026 it has not been peer-reviewed, and no human-readable proof has been
published. The "unconditional" results inherit that status.

## What is new and what is not

The mathematics is classical. Ankeny (1952) proved `n(χ) ≪ (log q)²` under GRH, and Bach (1990)
proved `n(χ) ≤ 2 (log q)²`. Our bound loses `ε` in the exponent, and its constant is ineffective
because it uses the prime number theorem through a limit. The contribution of this repository is:

* a complete machine-checked derivation from the statement proved in Lean by Alpöge;
* an explicit, uniform constant in the `L'/L` bound;
* reusable components that are not yet in Mathlib: Perron's formula for `1/s²`, shifting a
  vertical contour, a polynomial bound for `L(χ, s)` on `Re s > 0`, and a holomorphic logarithm
  on a disc.

## Building

```bash
lake exe cache get   # Mathlib cache
lake build
```

## Layout

| File | Contents |
|---|---|
| `GRHConsequences/LBound.lean` | `‖L(χ,s)‖ ≤ (q+1)‖s‖/Re s`, proved by Abel summation, a Mellin transform and the identity theorem |
| `GRHConsequences/LogDeriv.lean` | holomorphic log on a disc, Borel–Carathéodory with a Cauchy estimate, and the `L'/L` bound |
| `GRHConsequences/Kernel.lean` | Perron's formula for `1/s²`, by Mellin inversion |
| `GRHConsequences/ContourShift.lean` | moving a vertical line of integration |
| `GRHConsequences/Explicit.lean` | Perron's formula for `−L'/L`, by Fubini, then the contour shift and the bound |
| `GRHConsequences/Main.lean` | the main theorem, using the prime number theorem for `θ` |
| `GRHConsequences/Legendre.lean` | the least quadratic non-residue |
| `unconditional/` | the combination with the Lean proof of GRH |
| `paper/` | the paper: `paper.tex` (Russian, main) and `paper-en.tex` (English) |
| `.claude/skills/analiticheskaya-zapiska/` | the writing-style skill used to write the Russian paper |

## Кратко по-русски

Формализация на Lean 4 классических следствий обобщённой гипотезы Римана для L-функций Дирихле.
Главный результат: наименьший квадратичный невычет по модулю p не превосходит C·(log p)^(2+ε).
Это гипотеза Виноградова, причём в сильной форме. Вместе с формальным доказательством GRH
(Алпёге, 2026) результат становится безусловным, с той же оговоркой о статусе этого доказательства.

Статья на русском: [paper/paper.pdf](paper/paper.pdf). Автор: Иванов Владислав Владимирович.

## License

Apache 2.0, as for Mathlib and the GRH formalization.
