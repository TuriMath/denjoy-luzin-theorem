import Mathlib

/-!
# Denjoy–Luzin theorem — statement B (Gauss)

Source (Wikipedia, "Denjoy–Luzin theorem"; Zygmund, *Trigonometric Series* I, Ch. VI, Thm 1.1):
> if a trigonometric series converges absolutely on a set of positive measure, then the sum of
> its coefficients converges absolutely, and in particular the trigonometric series converges
> absolutely everywhere.

Elementary phrasing: "a series of nonnegative terms converges" is written as
"its partial sums are bounded" (equivalent for nonnegative terms), with explicit finite sums
over `n = 1, …, N`.

Mapping, one line per part of the quote:
* "trigonometric series" — `a₀/2 + Σ_{n≥1} (aₙ cos nx + bₙ sin nx)` with real coefficient
  sequences `a b : ℕ → ℝ`, `x : ℝ`; the `n`-th term (`n ≥ 1`) is `term a b n x`. The constant
  `a₀/2` cannot affect convergence, so it does not appear.
* "converges absolutely at x" — `AbsConvAt a b x`: `∃ C, ∀ N, Σ_{n=1}^{N} |aₙ cos nx + bₙ sin nx| ≤ C`.
* "on a set of positive measure" — `∃ E : Set ℝ, 0 < volume E ∧ ∀ x ∈ E, AbsConvAt a b x`
  (Lebesgue measure on ℝ; `E` is not required to be measurable, which only makes the
  hypothesis weaker: the absolute-convergence set is Borel anyway).
* "the sum of its coefficients converges absolutely" —
  `∃ C, ∀ N, Σ_{n=1}^{N} (|aₙ| + |bₙ|) ≤ C`.
* "in particular … converges absolutely everywhere" — `∀ x : ℝ, AbsConvAt a b x`
  (stated as a conjunct, since it is part of the quoted statement).
-/

namespace TuriMath.DenjoyLuzin.B

open MeasureTheory Real

/-- The `n`-th term `aₙ cos nx + bₙ sin nx` of the trigonometric series. -/
noncomputable def term (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a n * Real.cos (n * x) + b n * Real.sin (n * x)

/-- The trigonometric series with coefficients `a, b` converges absolutely at `x`:
the partial sums `Σ_{n=1}^{N} |aₙ cos nx + bₙ sin nx|` are bounded. -/
def AbsConvAt (a b : ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, |term a b n x| ≤ C

/-- **Denjoy–Luzin theorem.** -/
def Statement : Prop :=
  ∀ a b : ℕ → ℝ,
    (∃ E : Set ℝ, 0 < volume E ∧ ∀ x ∈ E, AbsConvAt a b x) →
      (∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (|a n| + |b n|) ≤ C) ∧
      (∀ x : ℝ, AbsConvAt a b x)

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- The zero series converges absolutely everywhere. -/
lemma absConvAt_zero (x : ℝ) : AbsConvAt (fun _ => 0) (fun _ => 0) x :=
  ⟨0, fun N => by simp [term]⟩

/-- Hypotheses satisfiable: `a = b = 0`, `E = [0,1]` of measure `1 > 0`. -/
example : ∃ a b : ℕ → ℝ, ∃ E : Set ℝ, 0 < volume E ∧ ∀ x ∈ E, AbsConvAt a b x :=
  ⟨fun _ => 0, fun _ => 0, Set.Icc 0 1, by simp, fun x _ => absConvAt_zero x⟩

/-- A non-trivial case: `cos x` alone (`a₁ = 1`, everything else `0`) converges absolutely
everywhere, since every partial sum is `|cos x| ≤ 1` (or `0` for `N = 0`). -/
example (x : ℝ) : AbsConvAt (fun n => if n = 1 then 1 else 0) (fun _ => 0) x := by
  refine ⟨1, fun N => ?_⟩
  have h : ∀ n ∈ Finset.Icc 1 N, n ≠ 1 →
      |term (fun n => if n = 1 then 1 else 0) (fun _ => 0) n x| = 0 := by
    intro n _ hn; simp [term, hn]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [Finset.sum_eq_single_of_mem 1 (by simp; omega) h]
    simpa [term] using abs_cos_le_one x

/-! ## Concrete checks -/

/-- At `x = 0` the `n`-th term is just `aₙ` (e.g. `n = 5`: `a₅ cos 0 + b₅ sin 0 = a₅`). -/
example (a b : ℕ → ℝ) (n : ℕ) : term a b n 0 = a n := by simp [term]

/-- At `x = π/2`, `n = 1`: `a₁ cos(π/2) + b₁ sin(π/2) = b₁`. -/
example (a b : ℕ → ℝ) : term a b 1 (π / 2) = b 1 := by simp [term]

/-- Coefficient-sum for `a₁ = 1, a₂ = 2, b = 0`, `N = 2`: `|1| + |0| + |2| + |0| = 3`. -/
example : ∑ n ∈ Finset.Icc 1 2,
    (|(fun n : ℕ => (n : ℝ)) n| + |(fun _ : ℕ => (0 : ℝ)) n|) = 3 := by
  simp [Finset.sum_Icc_succ_top]; norm_num

end TuriMath.DenjoyLuzin.B
