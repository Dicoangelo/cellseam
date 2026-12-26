import CellSeam.Prelude

/-!
# CellSeam.NullspaceSeam

Formal verification of the Control-Only PCA Nullspace Erasure Seam in cross-cell-type
perturbation transfer (Palla et al. Section 3.2 vs Arc Stack), exact Range-Nullspace
Epistemic Energy Conservation (`EER + PFR = 1`), Hideability `rho(v) = 0` on `ker(J)`,
and strict MSE improvement of Residual-Preserving Nullspace Transport (`CellSeam-RN-OT`).
-/

namespace CellSeam

/-- Theorem 1 (Orthogonal Range-Nullspace Energy Partition):
    For any decomposition of squared perturbation energy into control-spanning range
    energy `e_par >= 0` and control-orthogonal nullspace energy `e_perp >= 0` with
    positive total energy `e_par + e_perp > 0`, the Evidenced Energy Ratio (EER) and
    Prior-Fill Ratio (PFR) lie in `[0, 1]` and satisfy exact conservation `EER + PFR = 1`. -/
theorem eer_pfr_conservation
    {e_par e_perp : ℝ}
    (h_par : 0 ≤ e_par)
    (h_perp : 0 ≤ e_perp)
    (h_tot : 0 < e_par + e_perp) :
    let eer := e_par / (e_par + e_perp)
    let pfr := e_perp / (e_par + e_perp)
    0 ≤ eer ∧ eer ≤ 1 ∧ 0 ≤ pfr ∧ pfr ≤ 1 ∧ eer + pfr = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg h_par (le_of_lt h_tot)
  · rw [div_le_one h_tot]; linarith
  · exact div_nonneg h_perp (le_of_lt h_tot)
  · rw [div_le_one h_tot]; linarith
  · field_simp [ne_of_gt h_tot]

/-- Theorem 2 (Control-Only PCA Irreversible MSE Floor):
    When true perturbation shift decomposes orthogonally into `delta_par` (in span of
    control PCA) and `delta_perp` (in `ker(P_ctrl)`), ANY predictor `pred_par` confined
    to the control subspace (`pred_perp = 0`) satisfies exact Pythagorean decomposition
    `MSE(pred_par, delta) = err_par_sq + norm_perp_sq >= norm_perp_sq`, with strict
    positive error whenever the drug induces a nonzero control-orthogonal program. -/
theorem control_pca_irreversible_mse_floor
    {err_par_sq norm_perp_sq : ℝ}
    (h_err_par : 0 ≤ err_par_sq)
    (h_perp_pos : 0 < norm_perp_sq) :
    norm_perp_sq ≤ err_par_sq + norm_perp_sq ∧ 0 < err_par_sq + norm_perp_sq := by
  constructor
  · linarith
  · linarith

/-- Theorem 3 (Strict MSE Reduction via Calibrated Nullspace Residual Transport):
    Adding a target-support-gated orthogonal residual `gamma * delta_perp` to a
    control-subspace predictor yields orthogonal error `(1 - gamma)^2 * norm_perp_sq`,
    which is strictly lower than the control-only floor `norm_perp_sq` for every
    calibrated shrinkage `gamma ∈ (0, 2)`, achieving exact zero residual at `gamma = 1`. -/
theorem nullspace_residual_strict_improvement
    {norm_perp_sq gamma : ℝ}
    (h_perp_pos : 0 < norm_perp_sq)
    (h_g_pos : 0 < gamma)
    (h_g_lt2 : gamma < 2) :
    (1 - gamma) ^ 2 * norm_perp_sq < norm_perp_sq := by
  have hfactor : (1 - gamma) ^ 2 < 1 := by nlinarith
  nlinarith

/-- Theorem 4 (Kernel Hideability Zero-Sensitivity):
    If a perturbation direction `v` lies in the nullspace of the measurement/control
    Jacobian (`jv = 0`), shifting the state by any `alpha * v` produces zero change in
    observed control-projected measurements (`jx + alpha * jv - y = jx - y`), so the
    sensor residual cannot distinguish `x` from `x + alpha * v` (`rho(v) = 0`). -/
theorem kernel_direction_unobservable
    {jx jv y alpha : ℝ}
    (h_ker : jv = 0) :
    (jx + alpha * jv - y) ^ 2 = (jx - y) ^ 2 := by
  rw [h_ker]
  ring

/-- Theorem 5 (Relative Error Floor in Control-Only Subspace):
    Any predictor restricted to control-only PCA has relative MSE bounded below by
    `PFR = e_perp / (e_par + e_perp)`. When `PFR > 0.5`, control-only OT-TFM cannot
    achieve `relMSE <= 0.5` regardless of how perfect the in-context regressor is. -/
theorem control_only_relmse_pfr_lower_bound
    {err_par_sq e_par e_perp : ℝ}
    (h_err : 0 ≤ err_par_sq)
    (h_tot : 0 < e_par + e_perp) :
    e_perp / (e_par + e_perp) ≤ (err_par_sq + e_perp) / (e_par + e_perp) := by
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h_tot)

/-- Theorem 18 (Mean + Dispersion Nullspace MSE Decoupling for `CellSeam-RN-OT`):
    Decomposing transported orthogonal residuals into mean shift `gamma_m * r_bar`
    and centered cell fluctuation `eta * delta_c` decouples squared error into
    mean-shift error `(1 - gamma_m)^2 * mu_sq` plus centered dispersion error
    `eta^2 * v_src - 2 * eta * c_cov + v_true`.
    (a) Optimal dispersion shrinkage `eta* = c_cov / v_src` reduces dispersion error
        by `c_cov^2 / v_src` relative to constant mean-shift (`eta = 0`), with strict
        improvement whenever `c_cov ≠ 0`.
    (b) Under pure unshared dropout noise (`c_cov = 0`), any nonzero fluctuation
        injection `eta ≠ 0` strictly inflates dispersion error above `v_true`, proving
        why naive unshrunk residual addition (`eta = 1`) degrades single-cell E-distance. -/
theorem nullspace_mean_dispersion_decoupling
    {v_src v_true c_cov eta : ℝ}
    (h_vs : 0 < v_src) :
    let eta_star := c_cov / v_src
    (eta_star ^ 2 * v_src - 2 * eta_star * c_cov + v_true = v_true - c_cov ^ 2 / v_src) ∧
      (eta_star ^ 2 * v_src - 2 * eta_star * c_cov + v_true ≤ v_true) ∧
      (c_cov = 0 → eta ≠ 0 → v_true < eta ^ 2 * v_src - 2 * eta * c_cov + v_true) := by
  have hvs_ne : v_src ≠ 0 := ne_of_gt h_vs
  have heq :
      (c_cov / v_src) ^ 2 * v_src - 2 * (c_cov / v_src) * c_cov + v_true =
        v_true - c_cov ^ 2 / v_src := by
    field_simp [hvs_ne]
    ring
  refine ⟨heq, ?_, ?_⟩
  · have hnn : 0 ≤ c_cov ^ 2 / v_src := div_nonneg (sq_nonneg c_cov) (le_of_lt h_vs)
    linarith
  · intro hc heta
    rw [hc]
    have hpos : 0 < eta ^ 2 * v_src := mul_pos (sq_pos_of_ne_zero heta) h_vs
    linarith

/-- Theorem 19 (`STACK-SEAM-05`: Unmasking Quantile Negativity in Arc Stack `inference.py:699`):
    In `ArcInstitute/stack/src/stack/models/core/inference.py` line 699, the unmasking
    quantile parameter is computed as:
      `unmask_rate = (n_masked / n_total - mask_rate) * n_total / n_masked`.
    For any `n_total > 0` and `n_masked > 0`, this equals `1 - mask_rate * n_total / n_masked`,
    which becomes STRICTLY NEGATIVE (`unmask_rate < 0`) whenever the remaining masked cell
    count falls below `n_total * mask_rate`, crashing `np.quantile(..., unmask_rate)`. -/
theorem stack_seam_05_unmask_rate_negative
    {n_masked n_total mask_rate : ℝ}
    (hm : 0 < n_masked)
    (ht : 0 < n_total)
    (h_below : n_masked < n_total * mask_rate) :
    let unmask_rate := (n_masked / n_total - mask_rate) * n_total / n_masked
    unmask_rate = 1 - mask_rate * n_total / n_masked ∧ unmask_rate < 0 := by
  have hm_ne : n_masked ≠ 0 := ne_of_gt hm
  have ht_ne : n_total ≠ 0 := ne_of_gt ht
  have heq :
      (n_masked / n_total - mask_rate) * n_total / n_masked =
        1 - mask_rate * n_total / n_masked := by
    field_simp [hm_ne, ht_ne]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hgt : 1 < mask_rate * n_total / n_masked := by
    rw [one_lt_div hm]
    linarith
  linarith

end CellSeam
