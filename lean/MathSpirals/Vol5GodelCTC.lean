/-
  Volume V: Lorentzian Spacetime & Causal Spirals (Exhibit 24: Kurt Gödel's 1949 CTC).
  Complete real-analytic proof on `ℝ` of Gödel's critical horizon
      r_c = (2 / ω) · ln(1 + √2)
  and the exact causal phase-transition theorem:
      g_φφ(ω, r) < 0  ↔  r > r_c
  showing that for `r > r_c`, the closed azimuthal circle `(t₀, r, φ, z₀)` (`φ ∈ S¹`)
  has strictly negative Lorentzian interval `ds² < 0`—a Closed Timelike Curve (CTC).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

noncomputable section

namespace MathSpirals.Vol5GodelCTC

open Real

-- ============================================================================
-- 1. Strict Monotonicity of Real.sinh & Evaluation at ln(1 + √2)
-- ============================================================================

/-- Elementary real-analytic proof that `Real.sinh` is strictly increasing on `ℝ`. -/
theorem sinh_strictMono : StrictMono Real.sinh := by
  intro a b hab
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  linarith

theorem sinh_pos_iff {u : ℝ} : 0 < Real.sinh u ↔ 0 < u := by
  have h0 : Real.sinh 0 = 0 := by simp [Real.sinh_eq]
  calc
    0 < Real.sinh u ↔ Real.sinh 0 < Real.sinh u := by rw [h0]
    _ ↔ 0 < u := sinh_strictMono.lt_iff_lt

/-- Key logarithmic identity: `sinh(ln(1 + √2)) = 1`. -/
theorem sinh_log_one_add_sqrt_two :
    Real.sinh (Real.log (1 + Real.sqrt 2)) = 1 := by
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by
    nlinarith [hsq]
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
    apply inv_eq_of_mul_eq_one_right hprod
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

-- ============================================================================
-- 2. Gödel's 1949 Rotating Universe Metric & Critical Radius r_c
-- ============================================================================

/-- Gödel's critical horizon radius `r_c = (2 / ω) ln(1 + √2)` for cosmic vorticity `ω > 0`. -/
def godelCriticalRadius (ω : ℝ) : ℝ :=
  (2 / ω) * Real.log (1 + Real.sqrt 2)

/-- Azimuthal component `g_φφ(ω, r)` of Gödel's cylindrical line element
    `ds² = -dt² - (4/ω) sinh²(ωr/2) dt dφ + dr² + (2/ω²) sinh²(ωr/2) (1 - sinh²(ωr/2)) dφ² + dz²`. -/
def godelGPhiPhi (ω r : ℝ) : ℝ :=
  (2 / ω ^ 2) * Real.sinh (ω * r / 2) ^ 2 * (1 - Real.sinh (ω * r / 2) ^ 2)

/-- Full 4D Gödel metric quadratic form evaluated on a tangent vector `(dt, dr, dφ, dz)`. -/
def godelMetricInterval (ω r dt dr dφ dz : ℝ) : ℝ :=
  -(dt ^ 2) - (4 / ω) * Real.sinh (ω * r / 2) ^ 2 * dt * dφ +
    dr ^ 2 + godelGPhiPhi ω r * dφ ^ 2 + dz ^ 2

/-- Along the closed azimuthal circle `γ(φ) = (t₀, r, φ, z₀)` with tangent `(0, 0, 1, 0)`,
    the 4D Lorentzian line element equals `g_φφ(ω, r)`. -/
theorem godel_azimuthal_circle_interval (ω r : ℝ) :
    godelMetricInterval ω r 0 0 1 0 = godelGPhiPhi ω r := by
  unfold godelMetricInterval
  ring

/-- At `r = r_c`, `sinh(ω r_c / 2) = 1` and `g_φφ(ω, r_c) = 0`:
    the azimuthal circle is a closed null curve (the light cone tips to 45° horizontal). -/
theorem godel_sinh_at_critical_radius {ω : ℝ} (hω : 0 < ω) :
    Real.sinh (ω * godelCriticalRadius ω / 2) = 1 := by
  unfold godelCriticalRadius
  have harg : ω * ((2 / ω) * Real.log (1 + Real.sqrt 2)) / 2 = Real.log (1 + Real.sqrt 2) := by
    field_simp [hω.ne']
  rw [harg]
  exact sinh_log_one_add_sqrt_two

theorem godel_critical_horizon_is_null {ω : ℝ} (hω : 0 < ω) :
    godelGPhiPhi ω (godelCriticalRadius ω) = 0 := by
  unfold godelGPhiPhi
  rw [godel_sinh_at_critical_radius hω]
  ring

/-- **Kurt Gödel's Closed Timelike Curve Theorem (1949)**:
    For cosmic rotation `ω > 0` and radial coordinate `r > 0`, the closed azimuthal circle
    `φ ↦ (t₀, r, φ, z₀)` becomes strictly timelike (`g_φφ(ω, r) < 0`) if and only if
    `r > r_c = (2 / ω) ln(1 + √2)`! -/
theorem godel_ctc_timelike_iff {ω r : ℝ} (hω : 0 < ω) (hr : 0 < r) :
    godelGPhiPhi ω r < 0 ↔ godelCriticalRadius ω < r := by
  unfold godelGPhiPhi
  have hscale : 0 < 2 / ω ^ 2 := by positivity
  have hu_pos : 0 < ω * r / 2 := by positivity
  have hsinh_pos : 0 < Real.sinh (ω * r / 2) := sinh_pos_iff.mpr hu_pos
  have hsq_pos : 0 < Real.sinh (ω * r / 2) ^ 2 := sq_pos_of_pos hsinh_pos
  have hpref : 0 < (2 / ω ^ 2) * Real.sinh (ω * r / 2) ^ 2 := mul_pos hscale hsq_pos
  -- Factor sign of g_φφ: positive prefactor times (1 - sinh²(ωr/2))
  have hsign :
      (2 / ω ^ 2) * Real.sinh (ω * r / 2) ^ 2 * (1 - Real.sinh (ω * r / 2) ^ 2) < 0 ↔
        1 < Real.sinh (ω * r / 2) := by
    constructor
    · intro hneg
      have h1 : 1 - Real.sinh (ω * r / 2) ^ 2 < 0 := by
        by_contra hge
        push_neg at hge
        have : 0 ≤ (2 / ω ^ 2) * Real.sinh (ω * r / 2) ^ 2 * (1 - Real.sinh (ω * r / 2) ^ 2) :=
          mul_nonneg hpref.le hge
        linarith
      nlinarith [hsinh_pos]
    · intro hgt1
      have hsub : 1 - Real.sinh (ω * r / 2) ^ 2 < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hpref hsub
  rw [hsign, ← godel_sinh_at_critical_radius hω, sinh_strictMono.lt_iff_lt]
  constructor <;> intro hlt
  · have h2 : ω * godelCriticalRadius ω < ω * r := by linarith
    exact lt_of_mul_lt_mul_left h2 hω.le
  · have h2 : ω * godelCriticalRadius ω < ω * r := mul_lt_mul_of_pos_left hlt hω
    linarith

end MathSpirals.Vol5GodelCTC
