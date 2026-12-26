import CellSeam.Prelude

/-!
# CellSeam.ObliqueNMFParadox

Formal mathematical diagnosis and resolution of Palla et al. Appendix G.2
("NMF improves cosine by +0.117 avg / +0.19 on Jurkat & HepG2 while relMSE degrades").

Proves:
1. Exact scale-invariance of cosine similarity under positive rescaling `alpha > 0`.
2. Exact Pythagorean relMSE reduction under optimal scale calibration `alpha* = c / a`.
3. Exact Gram cross-term inflation `2 * g_12 * e_1 * e_2` in non-orthogonal factorizations.
4. Exact quadratic bias `(1 - beta)^2 * s^2` induced by `_shift_nonneg` when an
   in-context regressor shrinks shifted coordinates toward zero.
5. Zero-shift energy preservation of Signed Dual-Cone Decomposition `Delta = D+ - D-`.
6. Strict dominance of calibrated predictors over the zero/Mean baseline (`relMSE = 1 - cos^2 < 1`).
-/

namespace CellSeam

/-- Theorem 6 (Cosine Scale Invariance):
    For any positive calibration factor `alpha > 0`, rescaling a prediction vector by `alpha`
    leaves its cosine similarity `c / (sqrt(a) * sqrt(b))` strictly invariant. -/
theorem cosine_scale_invariance
    {alpha c a b : ℝ}
    (h_alpha : 0 < alpha)
    (h_a : 0 < a)
    (h_b : 0 < b) :
    (alpha * c) / (Real.sqrt (alpha ^ 2 * a) * Real.sqrt b) =
      c / (Real.sqrt a * Real.sqrt b) := by
  have hsq : Real.sqrt (alpha ^ 2 * a) = alpha * Real.sqrt a := by
    rw [Real.sqrt_mul (sq_nonneg alpha), Real.sqrt_sq (le_of_lt h_alpha)]
  rw [hsq]
  have ha_ne : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h_a)
  have hb_ne : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h_b)
  have halpha_ne : alpha ≠ 0 := ne_of_gt h_alpha
  field_simp [ha_ne, hb_ne, halpha_ne]
  ring

/-- Theorem 7 (Pythagorean MSE Calibration Theorem):
    Let `a = ||y_hat||^2 > 0`, `b = ||y||^2 > 0`, and `c = <y_hat, y>`.
    The uncalibrated squared error is `a - 2c + b`.
    Under optimal scalar calibration `alpha* = c / a`, the squared error is
    `(alpha*)^2 * a - 2 * alpha* * c + b = (a - 2c + b) - (c - a)^2 / a`,
    which is NEVER larger and STRICTLY smaller whenever `c ≠ a`. -/
theorem pythagorean_mse_calibration
    {a b c : ℝ}
    (h_a : 0 < a) :
    let alpha_star := c / a
    let mse_uncal := a - 2 * c + b
    let mse_cal := alpha_star ^ 2 * a - 2 * alpha_star * c + b
    mse_cal = mse_uncal - (c - a) ^ 2 / a ∧ mse_cal ≤ mse_uncal := by
  have ha_ne : a ≠ 0 := ne_of_gt h_a
  have heq : (c / a) ^ 2 * a - 2 * (c / a) * c + b = (a - 2 * c + b) - (c - a) ^ 2 / a := by
    field_simp [ha_ne]
    ring
  refine ⟨heq, ?_⟩
  have hnonneg : 0 ≤ (c - a) ^ 2 / a := div_nonneg (sq_nonneg (c - a)) (le_of_lt h_a)
  linarith

/-- Theorem 8 (Strict Improvement When Uncalibrated NMF Mis-Scales):
    Whenever `c ≠ a` (positive cosine but wrong global magnitude), scale calibration
    strictly improves MSE while keeping cosine identical (Theorem 6). -/
theorem pythagorean_mse_strict_when_miscalibrated
    {a b c : ℝ}
    (h_a : 0 < a)
    (h_ne : c ≠ a) :
    (c / a) ^ 2 * a - 2 * (c / a) * c + b < a - 2 * c + b := by
  have h := (pythagorean_mse_calibration (b := b) (c := c) h_a).1
  have hpos : 0 < (c - a) ^ 2 / a := by
    apply div_pos
    · exact sq_pos_of_ne_zero (sub_ne_zero.mpr h_ne)
    · exact h_a
  linarith

/-- Theorem 9 (Non-Orthogonal Gram Cross-Term Error Inflation):
    In a non-orthogonal basis with component errors `e1, e2`, basis norms `g11, g22`,
    and off-diagonal Gram inner product `g12 = <h1, h2>`, reconstructed squared error
    `g11*e1^2 + 2*g12*e1*e2 + g22*e2^2` strictly exceeds the orthogonal diagonal sum
    whenever `g12 * e1 * e2 > 0`, explaining why independent per-component regression
    on non-orthogonal NMF inflates relMSE relative to orthogonal PCA. -/
theorem oblique_gram_cross_term_inflation
    {g11 g22 g12 e1 e2 : ℝ}
    (h_cross : 0 < g12 * e1 * e2) :
    g11 * e1 ^ 2 + g22 * e2 ^ 2 <
      g11 * e1 ^ 2 + 2 * g12 * e1 * e2 + g22 * e2 ^ 2 := by
  linarith

/-- Theorem 10 (`_shift_nonneg` Bias Propagation in Signed Perturbation NMF):
    When signed log-fold-change `y` is shifted by `s > 0` to `y + s >= 0` for NMF,
    and an in-context regressor exhibits multiplicative shrinkage `beta ∈ (0, 1)` on the
    shifted target `y_hat_shifted = beta * (y + s)`, unshifting produces
    `y_hat = beta * (y + s) - s = beta * y - (1 - beta) * s`. At zero true effect (`y = 0`),
    this injects systematic squared bias `(1 - beta)^2 * s^2 > 0`, quadratic in the outlier
    shift `s`. -/
theorem shift_nonneg_bias_propagation
    {s beta : ℝ}
    (h_s : 0 < s)
    (h_beta_lt : beta < 1) :
    let y_hat_at_zero := beta * (0 + s) - s
    y_hat_at_zero ^ 2 = (1 - beta) ^ 2 * s ^ 2 ∧ 0 < y_hat_at_zero ^ 2 := by
  have heq : (beta * (0 + s) - s) ^ 2 = (1 - beta) ^ 2 * s ^ 2 := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : 0 < (1 - beta) ^ 2 := sq_pos_of_pos (by linarith)
  have h2 : 0 < s ^ 2 := sq_pos_of_pos h_s
  exact mul_pos h1 h2

/-- Theorem 11 (Signed Dual-Cone Zero-Shift Decomposition & Calibrated Dominance):
    (a) Splitting any signed response `delta` into `d_pos = max(delta, 0)` and
        `d_neg = max(-delta, 0)` reconstructs `delta = d_pos - d_neg` with zero shift
        and exact orthogonal energy conservation `d_pos^2 + d_neg^2 = delta^2`.
    (b) Any calibrated predictor with nonzero correlation `c ≠ 0` strictly beats the
        zero/Mean baseline (`relMSE = 1 - c^2 / (a * b) < 1`). -/
theorem dual_cone_energy_preservation (delta : ℝ) :
    let d_pos := max delta 0
    let d_neg := max (-delta) 0
    d_pos - d_neg = delta ∧ d_pos ^ 2 + d_neg ^ 2 = delta ^ 2 := by
  by_cases h : 0 ≤ delta
  · have hp : max delta 0 = delta := max_eq_left h
    have hn : max (-delta) 0 = 0 := max_eq_right (by linarith)
    simp only [hp, hn]
    constructor <;> ring
  · have hlt : delta < 0 := lt_of_not_ge h
    have hp : max delta 0 = 0 := max_eq_right (le_of_lt hlt)
    have hn : max (-delta) 0 = -delta := max_eq_left (by linarith)
    simp only [hp, hn]
    constructor <;> ring

theorem calibrated_beats_mean_baseline
    {a b c : ℝ}
    (h_a : 0 < a)
    (h_b : 0 < b)
    (h_c : c ≠ 0) :
    ((c / a) ^ 2 * a - 2 * (c / a) * c + b) / b < 1 := by
  have ha_ne : a ≠ 0 := ne_of_gt h_a
  have hnum : (c / a) ^ 2 * a - 2 * (c / a) * c + b = b - c ^ 2 / a := by
    field_simp [ha_ne]
    ring
  rw [hnum, div_lt_one h_b]
  have hpos : 0 < c ^ 2 / a := div_pos (sq_pos_of_ne_zero h_c) h_a
  linarith

end CellSeam
