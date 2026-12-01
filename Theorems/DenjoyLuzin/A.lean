import Mathlib

/-!
# Denjoy–Luzin theorem: statement A (Noether)

Source: Wikipedia, "Denjoy–Luzin theorem" (quoted in TuriMath/denjoy-luzin-theorem#1).
Denjoy (1912), Luzin (1912); Zygmund, *Trigonometric Series*, Vol. I, Ch. VI §1, Theorem 1.1.
-/

open MeasureTheory Real

namespace TuriMath.DenjoyLuzin.A

/-- The `n`-th term `aₙ cos nx + bₙ sin nx` of the trigonometric series with real coefficient sequences
`a`, `b`, at the real point `x`. -/
noncomputable def term (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a n * cos (n * x) + b n * sin (n * x)

/-- The trigonometric series `a₀/2 + Σ_{n≥1} (aₙ cos nx + bₙ sin nx)` converges absolutely at `x`:
`Σ_{n≥1} |aₙ cos nx + bₙ sin nx| < ∞`. The sum runs over `n ≥ 1` (index `n + 1`, `n : ℕ`); the constant
term `a₀/2` is a single finite number and does not affect convergence. -/
def AbsConvAt (a b : ℕ → ℝ) (x : ℝ) : Prop :=
  Summable fun n : ℕ => |term a b (n + 1) x|

/-- **Denjoy–Luzin theorem.** Line by line against the source quote:

* "a trigonometric series": real coefficient sequences `a b : ℕ → ℝ`, the series
  `a₀/2 + Σ_{n≥1} (aₙ cos nx + bₙ sin nx)` in a real variable `x` (Zygmund's setting, per the issue's note).
  `a 0` is `a₀`; `b 0` never occurs.
* "converges absolutely": `AbsConvAt a b x`, i.e. `Σ_{n≥1} |aₙ cos nx + bₙ sin nx|` is summable
  (absolute values of the terms, not of the coefficients).
* "on a set of positive measure": some `E : Set ℝ` with `0 < volume E` (Lebesgue measure) and
  `AbsConvAt a b x` for every `x ∈ E`. No measurability is assumed of `E` (`volume E` is then the outer
  measure); this is no extra generality in substance, since the set of points of absolute convergence is
  Borel and contains `E`, but it means no hypothesis is added.
* "then the sum of its coefficients converges absolutely": `Σ_{n≥1} (|aₙ| + |bₙ|)` is summable.
* "and in particular the trigonometric series converges absolutely everywhere": `AbsConvAt a b x` for every
  real `x`. Stated as a second conjunct, as the issue asks.
-/
def Statement : Prop :=
  ∀ (a b : ℕ → ℝ) (E : Set ℝ),
    0 < volume E →
    (∀ x ∈ E, AbsConvAt a b x) →
    (Summable fun n : ℕ => |a (n + 1)| + |b (n + 1)|) ∧ ∀ x : ℝ, AbsConvAt a b x

/-! ## Sanity section

The hypotheses of `Statement` can all hold at once: the zero series converges absolutely on `[0, 1]`, which has
Lebesgue measure `1 > 0`. -/

example : 0 < volume (Set.Icc (0 : ℝ) 1) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, AbsConvAt (fun _ => 0) (fun _ => 0) x := by
  refine ⟨by simp, fun x _ => ?_⟩
  simp [AbsConvAt, term, summable_zero]

/-- A non-trivial instance: `aₙ = 1/n²`, `bₙ = 0` converges absolutely at every `x` (here on `[0, 1]`). -/
example : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    AbsConvAt (fun n => 1 / (n : ℝ) ^ 2) (fun _ => 0) x := by
  intro x _
  unfold AbsConvAt term
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))
  simp only [zero_mul, add_zero, abs_mul]
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

/-- The hypothesis is not vacuous: `aₙ = 1`, `bₙ = 0` does not converge absolutely at `x = 0`. -/
example : ¬ AbsConvAt (fun _ => 1) (fun _ => 0) 0 := by
  simp [AbsConvAt, term, summable_const_iff]

end TuriMath.DenjoyLuzin.A
