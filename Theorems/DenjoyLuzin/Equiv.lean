import Theorems.DenjoyLuzin.A
import Theorems.DenjoyLuzin.B

/-!
# Denjoy–Luzin: A ↔ B (Euler)

The two statements differ only in phrasing absolute convergence: A uses `Summable` of the terms
indexed by `n + 1`, B uses bounded partial sums over `Finset.Icc 1 N`. The bridge is the standard fact
that for non-negative terms these agree. Each direction takes the other statement as hypothesis.
-/

open MeasureTheory

namespace TuriMath.DenjoyLuzin

lemma sum_Icc_eq_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma summable_iff_bdd (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    Summable (fun n : ℕ => f (n + 1)) ↔ ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, f n ≤ C := by
  constructor
  · intro h
    exact ⟨∑' n, f (n + 1), fun N => by
      rw [sum_Icc_eq_range]
      exact h.sum_le_tsum _ (fun n _ => hf _)⟩
  · rintro ⟨C, hC⟩
    exact summable_of_sum_range_le (fun n => hf _) (c := C) (fun N => by
      rw [← sum_Icc_eq_range]; exact hC N)

lemma absConv_iff (a b : ℕ → ℝ) (x : ℝ) :
    A.AbsConvAt a b x ↔ B.AbsConvAt a b x := by
  unfold A.AbsConvAt B.AbsConvAt
  exact summable_iff_bdd (fun n => |B.term a b n x|) (fun _ => abs_nonneg _)

theorem equiv : A.Statement ↔ B.Statement := by
  have hterm : ∀ a b n x, A.term a b n x = B.term a b n x := fun _ _ _ _ => rfl
  have hA : ∀ a b x, A.AbsConvAt a b x ↔ B.AbsConvAt a b x := absConv_iff
  have hc : ∀ a b : ℕ → ℝ, (Summable fun n : ℕ => |a (n + 1)| + |b (n + 1)|) ↔
      ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (|a n| + |b n|) ≤ C :=
    fun a b => summable_iff_bdd (fun n => |a n| + |b n|) (fun _ => by positivity)
  constructor
  · intro h a b ⟨E, hE, hx⟩
    obtain ⟨h1, h2⟩ := h a b E hE (fun x hx' => (hA a b x).2 (hx x hx'))
    exact ⟨(hc a b).1 h1, fun x => (hA a b x).1 (h2 x)⟩
  · intro h a b E hE hx
    obtain ⟨h1, h2⟩ := h a b ⟨E, hE, fun x hx' => (hA a b x).1 (hx x hx')⟩
    exact ⟨(hc a b).2 h1, fun x => (hA a b x).2 (h2 x)⟩

end TuriMath.DenjoyLuzin
