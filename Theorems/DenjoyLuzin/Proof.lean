import Theorems.DenjoyLuzin.A
import Theorems.DenjoyLuzin.Equiv

open MeasureTheory Real Filter Topology

namespace TuriMath.DenjoyLuzin

/-- Riemann–Lebesgue for a finite-measure set: `∫_F exp(-2 i n x) → 0`. -/
lemma rl_complex (F : Set ℝ) (hF : MeasurableSet F) (hfin : volume F ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ x in F, Complex.exp (-(2 * n * x : ℝ) * Complex.I)) atTop (𝓝 0) := by
  have hint : Integrable (F.indicator (fun _ => (1 : ℂ))) :=
    (integrable_indicator_iff hF).2 (integrableOn_const hfin)
  have h := Real.tendsto_integral_exp_smul_cocompact (F.indicator (fun _ => (1 : ℂ)))
  have hw : Tendsto (fun n : ℕ => (n : ℝ) / π) atTop (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact (tendsto_natCast_atTop_atTop.atTop_div_const pi_pos).mono_right le_sup_right
  refine (h.comp hw).congr (fun n => ?_)
  simp only [Function.comp]
  rw [← integral_indicator hF]
  congr 1
  ext x
  by_cases hx : x ∈ F
  · simp only [Set.indicator_of_mem hx, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_one]
    congr 1
    push_cast
    field_simp
  · simp [Set.indicator_of_notMem hx]

lemma rl_int (F : Set ℝ) (hF : MeasurableSet F) (hfin : volume F ≠ ⊤) (n : ℕ) :
    IntegrableOn (fun x : ℝ => Complex.exp (-(2 * n * x : ℝ) * Complex.I)) F := by
  refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const hfin) ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (-(2 * n * x : ℝ) * Complex.I)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

lemma rl_cos (F : Set ℝ) (hF : MeasurableSet F) (hfin : volume F ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ x in F, cos (2 * n * x)) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (rl_complex F hF hfin)
  simp only [Complex.zero_re] at h
  refine h.congr (fun n => ?_)
  simp only [Function.comp]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ (rl_int F hF hfin n)]
  congr 1; ext x
  simp only [Complex.reCLM_apply]
  rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, cos_neg]

lemma rl_sin (F : Set ℝ) (hF : MeasurableSet F) (hfin : volume F ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ x in F, sin (2 * n * x)) atTop (𝓝 0) := by
  have h := (Complex.continuous_im.tendsto 0).comp (rl_complex F hF hfin)
  simp only [Complex.zero_im] at h
  have h2 := h.neg
  rw [neg_zero] at h2
  refine h2.congr (fun n => ?_)
  simp only [Function.comp]
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ (rl_int F hF hfin n),
    ← integral_neg]
  congr 1; ext x
  simp only [Complex.imCLM_apply]
  rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, sin_neg, neg_neg]

lemma abs_term_le (a b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    |A.term a b n x| ≤ |a n| + |b n| := by
  unfold A.term
  calc |a n * cos (n * x) + b n * sin (n * x)|
      ≤ |a n * cos (n * x)| + |b n * sin (n * x)| := abs_add_le _ _
    _ ≤ |a n| + |b n| := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      · exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma sq_term (a b : ℝ) (n : ℕ) (x : ℝ) :
    (a * cos (n * x) + b * sin (n * x)) ^ 2 =
      (a ^ 2 + b ^ 2) / 2 + (a ^ 2 - b ^ 2) / 2 * cos (2 * n * x) + a * b * sin (2 * n * x) := by
  have h2 : (2 : ℝ) * n * x = 2 * (n * x) := by ring
  rw [h2, cos_two_mul, sin_two_mul]
  have := sin_sq_add_cos_sq (n * x)
  nlinarith [this]

/-- Core estimate: on a finite-measure set where the oscillatory integrals are small,
`∫_F |a cos nx + b sin nx| ≥ (|a|+|b|) μ / 8`. -/
lemma key (F : Set ℝ) (hF : MeasurableSet F) (hfin : volume F ≠ ⊤) (a b : ℝ) (n : ℕ)
    (hC : |∫ x in F, cos (2 * n * x)| ≤ (volume F).toReal / 8)
    (hS : |∫ x in F, sin (2 * n * x)| ≤ (volume F).toReal / 8) :
    (|a| + |b|) * ((volume F).toReal / 8) ≤ ∫ x in F, |a * cos (n * x) + b * sin (n * x)| := by
  set μ := (volume F).toReal with hμ
  have hμ0 : 0 ≤ μ := ENNReal.toReal_nonneg
  set C := ∫ x in F, cos (2 * n * x) with hCdef
  set S := ∫ x in F, sin (2 * n * x) with hSdef
  haveI : IsFiniteMeasure (volume.restrict F) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hfin⟩
  have hI : ∀ g : ℝ → ℝ, Continuous g → (∀ x, |g x| ≤ 1) → IntegrableOn g F := by
    intro g hg hb
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const hfin) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simpa using hb x
  have hc : IntegrableOn (fun x => cos (2 * n * x)) F :=
    hI _ (by fun_prop) (fun x => abs_cos_le_one _)
  have hs : IntegrableOn (fun x => sin (2 * n * x)) F :=
    hI _ (by fun_prop) (fun x => abs_sin_le_one _)
  -- ∫ t² 
  have hsq : ∫ x in F, (a * cos (n * x) + b * sin (n * x)) ^ 2
      = (a ^ 2 + b ^ 2) / 2 * μ + (a ^ 2 - b ^ 2) / 2 * C + a * b * S := by
    simp_rw [sq_term]
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul]
    · simp [setIntegral_const, hμ, Measure.real, hCdef, hSdef]; ring
    · exact integrable_const _
    · exact hc.const_mul _
    · exact (integrable_const _).add (hc.const_mul _)
    · exact hs.const_mul _
  have hr : 0 ≤ |a| + |b| := by positivity
  have hlow : (|a| + |b|) ^ 2 * (μ / 8) ≤ ∫ x in F, (a * cos (n * x) + b * sin (n * x)) ^ 2 := by
    rw [hsq]
    have h1 : |a ^ 2 - b ^ 2| ≤ (|a| + |b|) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
    have h2 : |a * b| ≤ (|a| + |b|) ^ 2 / 4 := by
      rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b, sq_nonneg (|a| - |b|)]
    have h3 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
    have e1 : |(a ^ 2 - b ^ 2) / 2 * C| ≤ (|a| + |b|) ^ 2 * (μ / 8) / 2 := by
      rw [abs_mul, abs_div, abs_two]
      calc |a ^ 2 - b ^ 2| / 2 * |C| ≤ (|a| + |b|) ^ 2 / 2 * (μ / 8) := by
            gcongr
        _ = _ := by ring
    have e2 : |a * b * S| ≤ (|a| + |b|) ^ 2 / 4 * (μ / 8) := by
      rw [abs_mul]
      gcongr
    have := neg_abs_le ((a ^ 2 - b ^ 2) / 2 * C)
    have := neg_abs_le (a * b * S)
    nlinarith [mul_le_mul_of_nonneg_right h3 hμ0, mul_nonneg (sq_nonneg (|a| + |b|)) hμ0]
  -- t² ≤ r |t|
  have hint_t : IntegrableOn (fun x => |a * cos (n * x) + b * sin (n * x)|) F := by
    refine Integrable.mono' (g := fun _ => |a| + |b|) (integrableOn_const hfin)
      (by fun_prop : Continuous fun x : ℝ => |a * cos (n * x) + b * sin (n * x)|).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h := abs_term_le (fun _ => a) (fun _ => b) n x
    simp only [A.term] at h
    simpa using h
  have hint_t2 : IntegrableOn (fun x => (a * cos (n * x) + b * sin (n * x)) ^ 2) F := by
    have := hint_t.const_mul (|a| + |b|)
    refine Integrable.mono' this (by fun_prop : Continuous fun x : ℝ => (a * cos (n * x) + b * sin (n * x)) ^ 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h := abs_term_le (fun _ => a) (fun _ => b) n x
    simp only [A.term] at h
    rw [Real.norm_eq_abs, abs_pow, sq]
    nlinarith [abs_nonneg (a * cos (n * x) + b * sin (n * x))]
  have hup : ∫ x in F, (a * cos (n * x) + b * sin (n * x)) ^ 2
      ≤ (|a| + |b|) * ∫ x in F, |a * cos (n * x) + b * sin (n * x)| := by
    rw [← integral_const_mul]
    refine setIntegral_mono hint_t2 (hint_t.const_mul _) (fun x => ?_)
    have h := abs_term_le (fun _ => a) (fun _ => b) n x
    simp only [A.term] at h
    rw [← sq_abs]
    nlinarith [abs_nonneg (a * cos (n * x) + b * sin (n * x))]
  have hfin2 : (|a| + |b|) ^ 2 * (μ / 8) ≤ (|a| + |b|) * ∫ x in F, |a * cos (n * x) + b * sin (n * x)| :=
    hlow.trans hup
  rcases hr.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [zero_mul]
    exact setIntegral_nonneg hF (fun x _ => abs_nonneg _)
  · have : (|a| + |b|) * ((|a| + |b|) * (μ / 8)) ≤ (|a| + |b|) * ∫ x in F, |a * cos (n * x) + b * sin (n * x)| := by
      nlinarith
    exact le_of_mul_le_mul_left this hpos

/-- The closed set `F m`: `|x| ≤ m` and all partial sums of `|term|` are `≤ m`. -/
def Fset (a b : ℕ → ℝ) (m : ℕ) : Set ℝ :=
  Set.Icc (-(m : ℝ)) m ∩ ⋂ N : ℕ, {x | ∑ n ∈ Finset.range N, |A.term a b (n + 1) x| ≤ m}

lemma Fset_closed (a b : ℕ → ℝ) (m : ℕ) : IsClosed (Fset a b m) := by
  refine isClosed_Icc.inter (isClosed_iInter fun N => isClosed_le ?_ continuous_const)
  unfold A.term
  fun_prop

lemma Fset_cover (a b : ℕ → ℝ) (x : ℝ) (hx : A.AbsConvAt a b x) :
    ∃ m : ℕ, x ∈ Fset a b m := by
  obtain ⟨m1, hm1⟩ := exists_nat_ge (∑' n : ℕ, |A.term a b (n + 1) x|)
  obtain ⟨m2, hm2⟩ := exists_nat_ge |x|
  refine ⟨max m1 m2, ?_, ?_⟩
  · rw [Set.mem_Icc]
    have : (m2 : ℝ) ≤ (max m1 m2 : ℕ) := by exact_mod_cast le_max_right _ _
    constructor <;> linarith [abs_le.1 hm2]
  · simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro N
    have : (m1 : ℝ) ≤ (max m1 m2 : ℕ) := by exact_mod_cast le_max_left _ _
    exact (hx.sum_le_tsum _ (fun n _ => abs_nonneg _)).trans (hm1.trans this)

theorem main : A.Statement := by
  intro a b E hE hx
  -- a closed set of positive finite measure on which partial sums are uniformly bounded
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 0 < volume (Fset a b m) := by
    by_contra hcon
    push_neg at hcon
    have h0 : ∀ m, volume (Fset a b m) = 0 := fun m => le_antisymm (hcon m) bot_le
    have hsub : E ⊆ ⋃ m, Fset a b m := fun x hxE => by
      obtain ⟨m, hm⟩ := Fset_cover a b x (hx x hxE)
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    have := measure_mono_null hsub (measure_iUnion_null h0)
    exact absurd hE (by simp [this])
  set F := Fset a b m with hFdef
  have hFm : MeasurableSet F := (Fset_closed a b m).measurableSet
  have hfin : volume F ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Set.Icc (-(m : ℝ)) m) ≠ ⊤)
      (measure_mono Set.inter_subset_left)
  have hμ : 0 < (volume F).toReal := ENNReal.toReal_pos hm.ne' hfin
  set μ := (volume F).toReal
  have hbd : ∀ x ∈ F, ∀ N, ∑ n ∈ Finset.range N, |A.term a b (n + 1) x| ≤ m := by
    intro x hxF N
    exact Set.mem_iInter.1 hxF.2 N
  -- oscillatory integrals are eventually small
  have hε : 0 < μ / 8 := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((rl_cos F hFm hfin).eventually (Metric.closedBall_mem_nhds 0 hε))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 ((rl_sin F hFm hfin).eventually (Metric.closedBall_mem_nhds 0 hε))
  set N0 := max N1 N2
  have hfinI : IsFiniteMeasure (volume.restrict F) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hfin⟩
  have hsum : Summable fun n : ℕ => |a (n + 1)| + |b (n + 1)| := by
    rw [← summable_nat_add_iff N0]
    refine summable_of_sum_range_le (c := 8 * m) (fun n => by positivity) (fun N => ?_)
    -- ∑ r_k μ/8 ≤ ∑ ∫|t_k| = ∫ ∑|t_k| ≤ m μ
    have hterm : ∀ n : ℕ, IntegrableOn (fun x => |A.term a b (n + 1) x|) F := by
      intro n
      refine Integrable.mono' (g := fun _ => |a (n + 1)| + |b (n + 1)|) (integrableOn_const hfin)
        (by unfold A.term; fun_prop : Continuous fun x : ℝ => |A.term a b (n + 1) x|).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      simpa using abs_term_le a b (n + 1) x
    have hterm' : ∀ n : ℕ, Integrable (fun x => |A.term a b (n + N0 + 1) x|) (volume.restrict F) :=
      fun n => hterm (n + N0)
    have h1 : ∀ n ∈ Finset.range N,
        (|a (n + N0 + 1)| + |b (n + N0 + 1)|) * (μ / 8) ≤ ∫ x in F, |A.term a b (n + N0 + 1) x| := by
      intro n _
      have hk : N1 ≤ n + N0 + 1 ∧ N2 ≤ n + N0 + 1 := by
        constructor <;> (have := le_max_left N1 N2; have := le_max_right N1 N2; omega)
      have := key F hFm hfin (a (n + N0 + 1)) (b (n + N0 + 1)) (n + N0 + 1)
        (by simpa using hN1 _ hk.1) (by simpa using hN2 _ hk.2)
      simpa [A.term] using this
    have h2 : ∑ n ∈ Finset.range N, (|a (n + N0 + 1)| + |b (n + N0 + 1)|) * (μ / 8)
        ≤ ∫ x in F, ∑ n ∈ Finset.range N, |A.term a b (n + N0 + 1) x| := by
      rw [integral_finsetSum _ (fun n _ => hterm' n)]
      exact Finset.sum_le_sum h1
    have h3 : ∫ x in F, ∑ n ∈ Finset.range N, |A.term a b (n + N0 + 1) x| ≤ ∫ x in F, (m : ℝ) := by
      refine setIntegral_mono_on (integrable_finsetSum _ (fun n _ => hterm' n))
        (integrableOn_const hfin) hFm (fun x hxF => ?_)
      have h := hbd x hxF (N0 + N)
      rw [Finset.sum_range_add] at h
      have hnn : 0 ≤ ∑ n ∈ Finset.range N0, |A.term a b (n + 1) x| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have e : ∀ n : ℕ, n + N0 + 1 = N0 + n + 1 := fun n => by omega
      simp only [e]
      linarith
    rw [setIntegral_const, smul_eq_mul, ← Finset.sum_mul] at *
    have h4 := h2.trans h3
    have h5 : (∑ n ∈ Finset.range N, (|a (n + N0 + 1)| + |b (n + N0 + 1)|)) * (μ / 8)
        ≤ (8 * m) * (μ / 8) := by
      have : volume.real F = μ := rfl
      rw [this] at h4
      linarith
    exact le_of_mul_le_mul_right h5 hε
  refine ⟨hsum, fun x => ?_⟩
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => abs_term_le a b (n + 1) x) hsum

end TuriMath.DenjoyLuzin
