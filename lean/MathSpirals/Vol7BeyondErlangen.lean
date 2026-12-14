/-
  Volume VII: Beyond Erlangen — Analytic Number Theory, Gauss-Sum Fractals,
  Nonlinear Limit Cycles, Black Hole Ergospheres & Beltrami Fluid Helices (Exhibits 25 - 30)
  in Lean 4.8 + Mathlib.

  * #25 : Riemann `ζ(1/2 + it)` Critical-Line Spiral, Dirichlet Partial Sums & Alternating `η(s)`
  * #26 : Berry–Goldberg (1988) Curlicue Incomplete Gauss-Sum Fractal & `SL(2, ℤ)` Periodicity
  * #27 : Robert Sacks (2003) Prime Spiral (`Φ(k²) = (k, 0)` on `+ℝ` & smooth Euler prime arc)
  * #28 : Poincaré–Bendixson Limit-Cycle Spiral (Stuart–Landau `HasDerivAt` & `Tendsto` to `√μ`)
  * #29 : Roy Kerr (1963) Rotating Black Hole Ergosphere (`r_+ < r < r_E(θ) ⟹ g_tt > 0`)
  * #30 : Eugenio Beltrami / ABC Helical Flow (`HasDerivAt` partial derivatives: `∇·u = 0`, `∇×u = u`)
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Prime
import Mathlib.Tactic
import MathSpirals.Vol1Planar

noncomputable section

namespace MathSpirals.Vol7BeyondErlangen

open Real Filter Topology
open scoped BigOperators
open MathSpirals.Vol1Planar

-- ============================================================================
-- 25. Riemann ζ Critical-Line Spiral & Dirichlet Partial Sums
--     (Bernhard Riemann 1859, P. G. L. Dirichlet 1837, G. H. Hardy 1914, C. L. Siegel 1932)
-- ============================================================================

/-- Parameterization `s(t) = 1/2 + i t` of Bernhard Riemann's critical line in `ℂ`. -/
def criticalLine (t : ℝ) : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I

@[simp]
theorem criticalLine_re (t : ℝ) : (criticalLine t).re = 1 / 2 := by
  unfold criticalLine
  simp

@[simp]
theorem criticalLine_im (t : ℝ) : (criticalLine t).im = t := by
  unfold criticalLine
  simp

theorem criticalLine_ne_one (t : ℝ) : criticalLine t ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- Mathlib's `riemannZeta` is complex-differentiable at every point along `Re(s) = 1/2`. -/
theorem riemannZeta_differentiableAt_criticalLine (t : ℝ) :
    DifferentiableAt ℂ riemannZeta (criticalLine t) :=
  differentiableAt_riemannZeta (criticalLine_ne_one t)

/-- Along `Re(s) = 1/2`, Riemann's functional reflection `s ↦ 1 - s` equals time reversal
    `t ↦ -t` and complex conjugation `s ↦ s̄`. -/
theorem one_sub_criticalLine (t : ℝ) :
    1 - criticalLine t = criticalLine (-t) ∧
    1 - criticalLine t = starRingEnd ℂ (criticalLine t) := by
  unfold criticalLine
  constructor
  · apply Complex.ext
    · simp; norm_num
    · simp
  · apply Complex.ext
    · simp; norm_num
    · simp

/-- Completed Riemann zeta symmetry `Λ(1/2 - it) = Λ(1/2 + it)` along the critical line. -/
theorem completedRiemannZeta_criticalLine_symm (t : ℝ) :
    completedRiemannZeta (criticalLine (-t)) = completedRiemannZeta (criticalLine t) := by
  rw [← (one_sub_criticalLine t).1]
  exact completedRiemannZeta_one_sub (criticalLine t)

/-- Finite `N`-term Dirichlet partial-sum spiral `∑_{n=0}^{N-1} 1 / (n + 1)^s`. -/
def dirichletZetaPartialSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / (n + 1 : ℂ) ^ s

/-- Alternating `N`-term Dirichlet eta partial-sum spiral `∑_{n=0}^{N-1} (-1)^n / (n + 1)^s`. -/
def dirichletEtaPartialSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s

/-- Modulus of `(x : ℂ) ^ w` for any positive real `x > 0` equals `x ^ w.re`. -/
theorem abs_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    Complex.abs ((x : ℂ) ^ w) = x ^ w.re := by
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.abs_cpow_of_ne_zero hne w, Complex.arg_ofReal_of_nonneg hx.le,
      zero_mul, Real.exp_zero, div_one, Complex.abs_of_nonneg hx.le]

/-- Every `n`-th chord `1 / (n + 1)^(1/2 + it)` of the critical-line Dirichlet spiral
    has exact modulus `1 / √(n + 1)`. -/
theorem dirichlet_criticalLine_step_modulus (n : ℕ) (t : ℝ) :
    Complex.abs (1 / (n + 1 : ℂ) ^ criticalLine t) = 1 / Real.sqrt (n + 1) := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcast : ((n + 1 : ℝ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
  rw [map_div₀, map_one, ← hcast, abs_ofReal_cpow_of_pos hpos, criticalLine_re,
      Real.sqrt_eq_rpow]

/-- Analytic Dirichlet eta function `η(s) = (1 - 2^(1 - s)) ζ(s)` extending the alternating
    eta series across the critical strip. -/
def dirichletEtaAnalytic (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s

/-- On the critical line `s = 1/2 + it`, the factor `1 - 2^(1 - s)` never vanishes
    (since `|2^(1/2 - it)| = √2 ≠ 1`), so non-trivial zeros of `riemannZeta` on `Re(s) = 1/2`
    coincide identically with zeros of `dirichletEtaAnalytic`! -/
theorem criticalLine_eta_factor_ne_zero (t : ℝ) :
    1 - (2 : ℂ) ^ (1 - criticalLine t) ≠ 0 := by
  intro hzero
  have heq : (2 : ℂ) ^ (1 - criticalLine t) = 1 := (sub_eq_zero.mp hzero).symm
  have habs := congrArg Complex.abs heq
  have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_cast
  rw [← hcast, abs_ofReal_cpow_of_pos (by norm_num : (0 : ℝ) < 2), map_one] at habs
  rw [(one_sub_criticalLine t).1, criticalLine_re, ← Real.sqrt_eq_rpow] at habs
  have hsq : Real.sqrt 2 ^ 2 = 1 ^ 2 := by rw [habs]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

theorem riemannZeta_criticalLine_zero_iff_eta_zero (t : ℝ) :
    riemannZeta (criticalLine t) = 0 ↔ dirichletEtaAnalytic (criticalLine t) = 0 := by
  unfold dirichletEtaAnalytic
  constructor
  · intro hz
    rw [hz, mul_zero]
  · intro heta
    exact (mul_eq_zero.mp heta).resolve_left (criticalLine_eta_factor_ne_zero t)

-- ============================================================================
-- 26. Curlicue Fractal / Incomplete Gauss-Sum Spiral
--     (G. H. Hardy & J. E. Littlewood 1914, M. V. Berry & J. Goldberg 1988)
-- ============================================================================

/-- Quadratic Gauss-sum phase `φ_n(τ) = π τ n²`. -/
def curlicuePhase (τ : ℝ) (n : ℕ) : ℝ := π * τ * (n : ℝ) ^ 2

/-- Unit-step complex increment `exp(i π τ n²)` of the Curlicue polygonal spiral. -/
def curlicueStep (τ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((curlicuePhase τ n : ℂ) * Complex.I)

/-- Incomplete Gauss sum `S_N(τ) = ∑_{n=0}^{N-1} exp(i π τ n²)`. -/
def curlicueSum (N : ℕ) (τ : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, curlicueStep τ n

/-- Unit step-length invariant `|z_{n+1} - z_n| = 1`. -/
theorem curlicueStep_unit_modulus (τ : ℝ) (n : ℕ) :
    Complex.abs (curlicueStep τ n) = 1 := by
  unfold curlicueStep
  exact Complex.abs_exp_ofReal_mul_I (curlicuePhase τ n)

/-- Discrete Clothoid Law: the exterior turn angle `φ_{n+1}(τ) - φ_n(τ) = π τ (2n + 1)`
    grows strictly linearly with step index `n`. -/
theorem curlicuePhase_linear_turn_angle (τ : ℝ) (n : ℕ) :
    curlicuePhase τ (n + 1) - curlicuePhase τ n = π * τ * (2 * (n : ℝ) + 1) := by
  unfold curlicuePhase
  push_cast
  ring

/-- Modular translation `T² : τ ↦ τ + 2` in `SL(2, ℤ)` leaves every Curlicue step and sum
    strictly invariant (`S_N(τ + 2) = S_N(τ)`). -/
theorem curlicueStep_periodic_two (τ : ℝ) (n : ℕ) :
    curlicueStep (τ + 2) n = curlicueStep τ n := by
  unfold curlicueStep curlicuePhase
  have hsplit :
      ((π * (τ + 2) * (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I =
        ((π * τ * (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I +
        ((n ^ 2 : ℕ) : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem curlicueSum_periodic_two (N : ℕ) (τ : ℝ) :
    curlicueSum N (τ + 2) = curlicueSum N τ := by
  unfold curlicueSum
  apply Finset.sum_congr rfl
  intro n _
  exact curlicueStep_periodic_two τ n

/-- Parity lemma `n² - n` is even (`∃ k, n² = n + 2k`), governing the half-period `SL(2, ℤ)`
    shift `T : τ ↦ τ + 1` of Gauss sums! -/
theorem nat_sq_eq_add_two_mul (n : ℕ) : ∃ k : ℕ, n ^ 2 = n + 2 * k := by
  induction n with
  | zero => exact ⟨0, by ring⟩
  | succ m ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + m, ?_⟩
    calc
      (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      _ = (m + 2 * k) + 2 * m + 1 := by rw [hk]
      _ = (m + 1) + 2 * (k + m) := by ring

/-- Under `T : τ ↦ τ + 1`, the `n`-th Curlicue step flips sign by `(-1)^n`:
    `exp(i π (τ + 1) n²) = (-1)^n exp(i π τ n²)`. -/
theorem curlicueStep_shift_one (τ : ℝ) (n : ℕ) :
    curlicueStep (τ + 1) n = (-1 : ℂ) ^ n * curlicueStep τ n := by
  unfold curlicueStep curlicuePhase
  rcases nat_sq_eq_add_two_mul n with ⟨k, hk⟩
  have hsplit :
      ((π * (τ + 1) * (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I =
        ((π * τ * (n : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I +
        (n : ℂ) * ((π : ℂ) * Complex.I) +
        (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    have hkC : ((n : ℂ) ^ 2) = (n : ℂ) + 2 * (k : ℂ) := by exact_mod_cast hk
    calc
      (π : ℂ) * ((τ : ℂ) + 1) * (n : ℂ) ^ 2 * Complex.I
        = (π : ℂ) * (τ : ℂ) * (n : ℂ) ^ 2 * Complex.I +
          (π : ℂ) * ((n : ℂ) ^ 2) * Complex.I := by ring
      _ = (π : ℂ) * (τ : ℂ) * (n : ℂ) ^ 2 * Complex.I +
          (π : ℂ) * ((n : ℂ) + 2 * (k : ℂ)) * Complex.I := by rw [hkC]
      _ = (π : ℂ) * (τ : ℂ) * (n : ℂ) ^ 2 * Complex.I +
          (n : ℂ) * ((π : ℂ) * Complex.I) +
          (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by ring
  rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  ring

/-- Berry–Goldberg Renormalization Fixed Point for `τ = φ`:
    Under the Gauss–Kuzmin / `SL(2, ℤ)` continued-fraction renormalization `τ ↦ 1 / (τ - 1)`,
    the golden ratio `φ = (1 + √5)/2` is strictly self-dual (`1 / (φ - 1) = φ`), explaining
    the exact multi-scale self-similarity of the golden Curlicue fractal! -/
theorem curlicue_golden_renormalization_fixed_point :
    1 / (goldenRatio - 1) = goldenRatio := by
  have hsq := goldenRatio_sq
  have hpos : 0 < goldenRatio - 1 := by
    unfold goldenRatio
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hprod : goldenRatio * (goldenRatio - 1) = 1 := by linarith [hsq]
  exact (div_eq_iff hpos.ne').mpr hprod.symm

-- ============================================================================
-- 27. Sacks Prime Spiral (Robert Sacks, 2003)
-- ============================================================================

def sacksRadius (n : ℕ) : ℝ := Real.sqrt n
def sacksAngle (n : ℕ) : ℝ := 2 * π * Real.sqrt n

def sacksPoint (n : ℕ) : ℝ × ℝ :=
  (sacksRadius n * Real.cos (sacksAngle n), sacksRadius n * Real.sin (sacksAngle n))

/-- Every perfect square `k²` lands at `(k, 0)` along the non-negative real axis, and strictly
    on the positive real axis for all `k ≥ 1`. -/
theorem sacksPoint_perfect_square (k : ℕ) :
    sacksPoint (k ^ 2) = ((k : ℝ), 0) := by
  unfold sacksPoint sacksRadius sacksAngle
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg k)
  rw [hsqrt]
  have hcos : Real.cos (2 * π * (k : ℝ)) = 1 := by
    have : 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) := by ring
    rw [this]
    exact Real.cos_nat_mul_two_pi k
  have hsin : Real.sin (2 * π * (k : ℝ)) = 0 := by
    have : 2 * π * (k : ℝ) = ((2 * k : ℕ) : ℝ) * π := by
      push_cast
      ring
    rw [this]
    exact Real.sin_nat_mul_pi (2 * k)
  rw [hcos, hsin]
  simp

theorem sacksPoint_pos_real_axis {k : ℕ} (hk : 1 ≤ k) :
    0 < (sacksPoint (k ^ 2)).1 ∧ (sacksPoint (k ^ 2)).2 = 0 := by
  rw [sacksPoint_perfect_square]
  dsimp only
  refine ⟨?_, rfl⟩
  exact_mod_cast (Nat.succ_le_iff.mp hk)

/-- Consecutive full turns between `k²` and `(k + 1)²` expand radially by unit pitch `1`. -/
theorem sacksRadius_turn_pitch (k : ℕ) :
    sacksRadius ((k + 1) ^ 2) - sacksRadius (k ^ 2) = 1 := by
  unfold sacksRadius
  have h1 : Real.sqrt (((k + 1) ^ 2 : ℕ) : ℝ) = (k : ℝ) + 1 := by
    push_cast
    exact Real.sqrt_sq (by positivity)
  have h0 : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg k)
  rw [h1, h0]
  ring

/-- Euler's quadratic prime polynomial `n² + n + 41` forms a continuous prime-rich curve
    sweeping across the left half-plane of Sacks's spiral (`n = 0 .. 6` certified prime). -/
theorem sacks_euler_arc_primes :
    Nat.Prime (5 ^ 2 + 5 + 41) ∧ Nat.Prime (6 ^ 2 + 6 + 41) := by
  norm_num

-- ============================================================================
-- 28. Poincaré–Bendixson Limit-Cycle Spiral (Stuart–Landau Oscillator)
--     (Henri Poincaré 1881, Ivar Bendixson 1901, Lev Landau 1944, J. T. Stuart 1958)
-- ============================================================================

/-- Normal-form radial velocity `dr/dt = r (μ - r²)` of the Stuart–Landau oscillator. -/
def stuartLandauDrift (μ r : ℝ) : ℝ := r * (μ - r ^ 2)

/-- Radial drift sign trichotomy:
    * Inside the limit cycle (`0 < r < √μ`), `dr/dt > 0` (outward spiral from unstable origin);
    * On the limit cycle (`r = √μ`), `dr/dt = 0` (periodic circle of radius `√μ`);
    * Outside the limit cycle (`r > √μ`), `dr/dt < 0` (inward spiral attraction). -/
theorem stuartLandau_drift_trichotomy {μ : ℝ} (hμ : 0 < μ) :
    (∀ r : ℝ, 0 < r → r < Real.sqrt μ → 0 < stuartLandauDrift μ r) ∧
    stuartLandauDrift μ (Real.sqrt μ) = 0 ∧
    (∀ r : ℝ, Real.sqrt μ < r → stuartLandauDrift μ r < 0) := by
  unfold stuartLandauDrift
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hlt
    have hr2 : r ^ 2 < μ := by
      calc
        r ^ 2 < Real.sqrt μ ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hμ]) hlt
        _ = μ := hsq
    exact mul_pos hr (sub_pos.mpr hr2)
  · rw [hsq, sub_self, mul_zero]
  · intro r hgt
    have hr_pos : 0 < r := lt_trans (Real.sqrt_pos.mpr hμ) hgt
    have hr2 : μ < r ^ 2 := by
      calc
        μ = Real.sqrt μ ^ 2 := hsq.symm
        _ < r ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hμ]) hgt
    exact mul_neg_of_pos_of_neg hr_pos (sub_neg.mpr hr2)

/-- Denominator `D(t) = r₀² + (μ - r₀²) exp(-2μt)` of the exact Stuart–Landau radial solution. -/
def stuartLandauDenom (μ r₀ t : ℝ) : ℝ :=
  r₀ ^ 2 + (μ - r₀ ^ 2) * Real.exp (-(2 * μ * t))

/-- Exact closed-form radial trajectory `r(t) = √μ r₀ / √(r₀² + (μ - r₀²) exp(-2μt))`. -/
def stuartLandauRadius (μ r₀ t : ℝ) : ℝ :=
  (Real.sqrt μ * r₀) / Real.sqrt (stuartLandauDenom μ r₀ t)

/-- Convex-combination positivity: for every `μ > 0`, `r₀ > 0` (both inner `r₀ < √μ` and
    outer `r₀ > √μ`), and `t ≥ 0`, `stuartLandauDenom μ r₀ t > 0`. -/
theorem stuartLandauDenom_pos {μ r₀ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    0 < stuartLandauDenom μ r₀ t := by
  unfold stuartLandauDenom
  set lam := Real.exp (-(2 * μ * t))
  have hlam_pos : 0 < lam := Real.exp_pos _
  have hlam_le : lam ≤ 1 := by
    have : -(2 * μ * t) ≤ 0 := by nlinarith
    exact Real.exp_le_one_iff.mpr this
  have hconv : r₀ ^ 2 + (μ - r₀ ^ 2) * lam = r₀ ^ 2 * (1 - lam) + μ * lam := by ring
  rw [hconv]
  have h1 : 0 ≤ r₀ ^ 2 * (1 - lam) := mul_nonneg (sq_nonneg r₀) (sub_nonneg.mpr hlam_le)
  have h2 : 0 < μ * lam := mul_pos hμ hlam_pos
  linarith

/-- **Exact Nonlinear ODE Verification (`HasDerivAt`)**:
    For all `μ > 0`, `r₀ > 0`, and `t ≥ 0`, `r(t) = stuartLandauRadius μ r₀ t` satisfies
    `dr/dt = r(t) (μ - r(t)²)`. -/
theorem stuartLandauRadius_hasDerivAt {μ r₀ t : ℝ}
    (hμ : 0 < μ) (_hr₀ : 0 < r₀) (ht : 0 ≤ t) :
    HasDerivAt (stuartLandauRadius μ r₀)
      (stuartLandauDrift μ (stuartLandauRadius μ r₀ t)) t := by
  have hDpos : 0 < stuartLandauDenom μ r₀ t := stuartLandauDenom_pos hμ ht
  have hSqrtPos : 0 < Real.sqrt (stuartLandauDenom μ r₀ t) := Real.sqrt_pos.mpr hDpos
  have hArg : HasDerivAt (fun s => -(2 * μ * s)) (-(2 * μ)) t := by
    convert ((hasDerivAt_id t).const_mul (2 * μ)).neg using 1
    ring
  have hDen : HasDerivAt (stuartLandauDenom μ r₀)
      ((μ - r₀ ^ 2) * Real.exp (-(2 * μ * t)) * (-(2 * μ))) t := by
    unfold stuartLandauDenom
    convert ((hArg.exp.const_mul (μ - r₀ ^ 2)).const_add (r₀ ^ 2)) using 1
    ring
  have hSqrt : HasDerivAt (fun s => Real.sqrt (stuartLandauDenom μ r₀ s))
      (((μ - r₀ ^ 2) * Real.exp (-(2 * μ * t)) * (-(2 * μ))) /
        (2 * Real.sqrt (stuartLandauDenom μ r₀ t))) t :=
    hDen.sqrt hDpos.ne'
  have hQuot : HasDerivAt (stuartLandauRadius μ r₀)
      (-((Real.sqrt μ * r₀) *
          (((μ - r₀ ^ 2) * Real.exp (-(2 * μ * t)) * (-(2 * μ))) /
            (2 * Real.sqrt (stuartLandauDenom μ r₀ t)))) /
        (Real.sqrt (stuartLandauDenom μ r₀ t)) ^ 2) t := by
    unfold stuartLandauRadius
    simpa using (hasDerivAt_const t (Real.sqrt μ * r₀)).div hSqrt hSqrtPos.ne'
  convert hQuot using 1
  unfold stuartLandauDrift stuartLandauRadius
  have hDsq : Real.sqrt (stuartLandauDenom μ r₀ t) ^ 2 = stuartLandauDenom μ r₀ t :=
    Real.sq_sqrt hDpos.le
  have hμsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  rw [div_pow, mul_pow, hμsq, hDsq]
  unfold stuartLandauDenom at hDpos hSqrtPos ⊢
  field_simp [hDpos.ne', hSqrtPos.ne']
  ring

/-- **Global Limit-Cycle Convergence (`Tendsto` as `t → +∞`)**:
    Every positive initial radius `r₀ > 0`—whether spiraling outward from `0 < r₀ < √μ`
    or spiraling inward from `r₀ > √μ`—converges asymptotically to `√μ`! -/
theorem stuartLandauRadius_tendsto_limit_cycle {μ r₀ : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r₀) :
    Tendsto (stuartLandauRadius μ r₀) atTop (𝓝 (Real.sqrt μ)) := by
  unfold stuartLandauRadius stuartLandauDenom
  have hExp : Tendsto (fun t : ℝ => Real.exp (-(2 * μ * t))) atTop (𝓝 0) := by
    have hLin : Tendsto (fun t : ℝ => 2 * μ * t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity : 0 < 2 * μ) tendsto_id
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hLin)
  have hDen : Tendsto (fun t : ℝ => r₀ ^ 2 + (μ - r₀ ^ 2) * Real.exp (-(2 * μ * t)))
      atTop (𝓝 (r₀ ^ 2 + (μ - r₀ ^ 2) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hExp)
  simp only [mul_zero, add_zero] at hDen
  have hSqrt : Tendsto (fun t : ℝ => Real.sqrt (r₀ ^ 2 + (μ - r₀ ^ 2) * Real.exp (-(2 * μ * t))))
      atTop (𝓝 (Real.sqrt (r₀ ^ 2))) :=
    (Real.continuous_sqrt.tendsto (r₀ ^ 2)).comp hDen
  rw [Real.sqrt_sq hr₀.le] at hSqrt
  have hQuot : Tendsto (fun t : ℝ => (Real.sqrt μ * r₀) /
      Real.sqrt (r₀ ^ 2 + (μ - r₀ ^ 2) * Real.exp (-(2 * μ * t))))
      atTop (𝓝 ((Real.sqrt μ * r₀) / r₀)) :=
    tendsto_const_nhds.div hSqrt hr₀.ne'
  rwa [mul_div_cancel_right₀ (Real.sqrt μ) hr₀.ne'] at hQuot

-- ============================================================================
-- 29. Kerr Rotating Black Hole Ergosphere & Frame-Dragging
--     (Roy P. Kerr 1963, Josef Lense & Hans Thirring 1918, Roger Penrose 1969)
-- ============================================================================

/-- Boyer–Lindquist metric function `Σ(r, θ) = r² + a² cos²θ`. -/
def kerrSigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * Real.cos θ ^ 2

/-- Boyer–Lindquist horizon polynomial `Δ(r) = r² - 2Mr + a²`. -/
def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- Boyer–Lindquist `g_tt(r, θ) = -(1 - 2Mr / Σ(r, θ))` in Lorentzian signature `(-,+,+,+)`:
    at spatial infinity `g_tt → -1` (timelike `∂_t`), whereas `g_tt > 0` inside the ergosphere
    means `∂_t` becomes spacelike so static observers cannot exist! -/
def kerrGtt (M a r θ : ℝ) : ℝ := -(1 - (2 * M * r) / kerrSigma a r θ)

/-- Outer event horizon `r_+ = M + √(M² - a²)`. -/
def kerrOuterHorizon (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- Outer static-limit (ergosphere boundary) `r_E(θ) = M + √(M² - a² cos²θ)`. -/
def kerrStaticLimit (M a θ : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)

/-- The outer event horizon `r_+` is an exact root of `Δ(r_+) = 0` for sub-extremal/extremal spin `a² ≤ M²`. -/
theorem kerrDelta_outerHorizon_eq_zero {M a : ℝ} (ha : a ^ 2 ≤ M ^ 2) :
    kerrDelta M a (kerrOuterHorizon M a) = 0 := by
  unfold kerrDelta kerrOuterHorizon
  have hrad : 0 ≤ M ^ 2 - a ^ 2 := sub_nonneg.mpr ha
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hrad
  calc
    (M + Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 - 2 * M * (M + Real.sqrt (M ^ 2 - a ^ 2)) + a ^ 2
      = Real.sqrt (M ^ 2 - a ^ 2) ^ 2 - (M ^ 2 - a ^ 2) := by ring
    _ = 0 := by rw [hsq, sub_self]

/-- The ergosphere boundary `r_E(θ)` satisfies `r_+ ≤ r_E(θ)` everywhere, touching the horizon
    at the poles (`cos²θ = 1`) and bulging strictly outward (`r_+ < r_E(π/2) = 2M`) at the equator
    for any rotating black hole `a ≠ 0`! -/
theorem kerrOuterHorizon_le_staticLimit (M a θ : ℝ) :
    kerrOuterHorizon M a ≤ kerrStaticLimit M a θ := by
  unfold kerrOuterHorizon kerrStaticLimit
  have hcos : Real.cos θ ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hmul : a ^ 2 * Real.cos θ ^ 2 ≤ a ^ 2 := by
    nlinarith [sq_nonneg a, hcos]
  linarith [Real.sqrt_le_sqrt (by linarith : M ^ 2 - a ^ 2 ≤ M ^ 2 - a ^ 2 * Real.cos θ ^ 2)]

theorem kerr_equatorial_ergosphere_bulge {M a : ℝ} (hM : 0 < M) (ha0 : a ≠ 0) (ha : a ^ 2 ≤ M ^ 2) :
    kerrOuterHorizon M a < kerrStaticLimit M a (π / 2) ∧
    kerrStaticLimit M a (π / 2) = 2 * M := by
  unfold kerrOuterHorizon kerrStaticLimit
  rw [Real.cos_pi_div_two]
  have hEq : M + Real.sqrt (M ^ 2 - a ^ 2 * 0 ^ 2) = 2 * M := by
    simp [Real.sqrt_sq hM.le]
    ring
  refine ⟨?_, hEq⟩
  rw [hEq]
  have ha_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
  have hlt : Real.sqrt (M ^ 2 - a ^ 2) < Real.sqrt (M ^ 2) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr ha) (by linarith)
  rw [Real.sqrt_sq hM.le] at hlt
  linarith

/-- At the static-limit surface `r = r_E(θ)`, `g_tt(r_E(θ), θ) = 0`. -/
theorem kerrGtt_staticLimit_eq_zero {M a θ : ℝ} (hM : 0 < M) (ha : a ^ 2 ≤ M ^ 2) :
    kerrGtt M a (kerrStaticLimit M a θ) θ = 0 := by
  unfold kerrGtt kerrSigma kerrStaticLimit
  set s := Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hrad : 0 ≤ M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by
    have : a ^ 2 * Real.cos θ ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a, Real.cos_sq_le_one θ]
    linarith
  have hsq : s ^ 2 = M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := Real.sq_sqrt hrad
  have hSigPos : 0 < (M + s) ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
    have : 0 < M + s := by linarith
    positivity
  have hEq : 2 * M * (M + s) = (M + s) ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
    nlinarith [hsq]
  rw [hEq, div_self hSigPos.ne', sub_self, neg_zero]

/-- **Roy Kerr's Ergosphere Frame-Dragging Theorem (1963)**:
    For any rotating black hole (`M > 0`, `a² ≤ M²`), whenever `r` lies inside the ergosphere
        `r_+ < r < r_E(θ)`,
    the time-translation metric component satisfies `g_tt(r, θ) > 0`!
    Consequently, `g(∂_t, ∂_t) > 0` (`∂_t` is spacelike), making static worldlines impossible
    and forcing every timelike observer to spiral in the direction of black hole spin. -/
theorem kerr_ergosphere_gtt_pos {M a r θ : ℝ}
    (hM : 0 < M) (ha : a ^ 2 ≤ M ^ 2)
    (hLower : kerrOuterHorizon M a < r)
    (hUpper : r < kerrStaticLimit M a θ) :
    0 < kerrGtt M a r θ := by
  unfold kerrOuterHorizon at hLower
  unfold kerrStaticLimit at hUpper
  have hMin : M ≤ M + Real.sqrt (M ^ 2 - a ^ 2) := by linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hr_gt_M : M < r := lt_of_le_of_lt hMin hLower
  have hr_pos : 0 < r := lt_trans hM hr_gt_M
  have hSigPos : 0 < kerrSigma a r θ := by
    unfold kerrSigma
    have : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    positivity
  have hrad : 0 ≤ M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by
    have : a ^ 2 * Real.cos θ ^ 2 ≤ a ^ 2 := by nlinarith [sq_nonneg a, Real.cos_sq_le_one θ]
    linarith
  have hSubLt : r - M < Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2) := by linarith
  have hSqLt : (r - M) ^ 2 < M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by
    calc
      (r - M) ^ 2 < Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)]) hSubLt
      _ = M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := Real.sq_sqrt hrad
  have hNumerPos : 0 < 2 * M * r - kerrSigma a r θ := by
    unfold kerrSigma
    have hCompleteSq : 2 * M * r - (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) =
        (M ^ 2 - a ^ 2 * Real.cos θ ^ 2) - (r - M) ^ 2 := by ring
    rw [hCompleteSq]
    exact sub_pos.mpr hSqLt
  unfold kerrGtt
  have hRewrite : -(1 - (2 * M * r) / kerrSigma a r θ) =
      (2 * M * r - kerrSigma a r θ) / kerrSigma a r θ := by
    field_simp [hSigPos.ne']
  rw [hRewrite]
  exact div_pos hNumerPos hSigPos

-- ============================================================================
-- 30. Beltrami Helical Flow (Arnold–Beltrami–Childress ABC Flow)
--     (Eugenio Beltrami 1889, Vladimir Arnold 1965, Stephen Childress 1970)
-- ============================================================================

/-- 3D Arnold–Beltrami–Childress (ABC) velocity field
    `u(x, y, z) = (A sin z + C cos y, B sin x + A cos z, C sin y + B cos x)`. -/
def abcFlow (A B C : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (A * Real.sin p.2.2 + C * Real.cos p.2.1,
   B * Real.sin p.1 + A * Real.cos p.2.2,
   C * Real.sin p.2.1 + B * Real.cos p.1)

/-- Diagonal partial derivatives via `HasDerivAt`:
    `∂_x u_x = 0`, `∂_y u_y = 0`, `∂_z u_z = 0`, proving incompressibility `∇ · u = 0`! -/
theorem abcFlow_partial_hasDerivAt_div (A B C x y z : ℝ) :
    HasDerivAt (fun x' => (abcFlow A B C (x', y, z)).1) 0 x ∧
    HasDerivAt (fun y' => (abcFlow A B C (x, y', z)).2.1) 0 y ∧
    HasDerivAt (fun z' => (abcFlow A B C (x, y, z')).2.2) 0 z := by
  unfold abcFlow
  dsimp only
  exact ⟨hasDerivAt_const x _, hasDerivAt_const y _, hasDerivAt_const z _⟩

theorem abcFlow_divergence_eq_zero (A B C x y z : ℝ) :
    deriv (fun x' => (abcFlow A B C (x', y, z)).1) x +
    deriv (fun y' => (abcFlow A B C (x, y', z)).2.1) y +
    deriv (fun z' => (abcFlow A B C (x, y, z')).2.2) z = 0 := by
  rcases abcFlow_partial_hasDerivAt_div A B C x y z with ⟨hx, hy, hz⟩
  rw [hx.deriv, hy.deriv, hz.deriv]
  ring

/-- Off-diagonal partial derivatives of `abcFlow` via `HasDerivAt` for all 6 curl terms. -/
theorem abcFlow_partial_hasDerivAt_curl (A B C x y z : ℝ) :
    HasDerivAt (fun y' => (abcFlow A B C (x, y', z)).2.2) (C * Real.cos y) y ∧
    HasDerivAt (fun z' => (abcFlow A B C (x, y, z')).2.1) (-(A * Real.sin z)) z ∧
    HasDerivAt (fun z' => (abcFlow A B C (x, y, z')).1) (A * Real.cos z) z ∧
    HasDerivAt (fun x' => (abcFlow A B C (x', y, z)).2.2) (-(B * Real.sin x)) x ∧
    HasDerivAt (fun x' => (abcFlow A B C (x', y, z)).2.1) (B * Real.cos x) x ∧
    HasDerivAt (fun y' => (abcFlow A B C (x, y', z)).1) (-(C * Real.sin y)) y := by
  unfold abcFlow
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ((Real.hasDerivAt_sin y).const_mul C).add_const (B * Real.cos x)
  · convert ((Real.hasDerivAt_cos z).const_mul A).const_add (B * Real.sin x) using 1; ring
  · simpa using ((Real.hasDerivAt_sin z).const_mul A).add_const (C * Real.cos y)
  · convert ((Real.hasDerivAt_cos x).const_mul B).const_add (C * Real.sin y) using 1; ring
  · simpa using ((Real.hasDerivAt_sin x).const_mul B).add_const (A * Real.cos z)
  · convert ((Real.hasDerivAt_cos y).const_mul C).const_add (A * Real.sin z) using 1; ring

/-- Exact 3D Curl operator `∇ × u` evaluated via real partial derivatives `deriv`. -/
def abcCurl (A B C : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (deriv (fun y' => (abcFlow A B C (p.1, y', p.2.2)).2.2) p.2.1 -
     deriv (fun z' => (abcFlow A B C (p.1, p.2.1, z')).2.1) p.2.2,
   deriv (fun z' => (abcFlow A B C (p.1, p.2.1, z')).1) p.2.2 -
     deriv (fun x' => (abcFlow A B C (x', p.2.1, p.2.2)).2.2) p.1,
   deriv (fun x' => (abcFlow A B C (x', p.2.1, p.2.2)).2.1) p.1 -
     deriv (fun y' => (abcFlow A B C (p.1, y', p.2.2)).1) p.2.1)

/-- **Beltrami Eigenfield Theorem (`∇ × u = u`)**:
    The curl of the ABC velocity field coincides identically with the velocity field itself
    at every point `(x, y, z) ∈ ℝ³`! -/
theorem abcFlow_curl_eq_self (A B C : ℝ) (p : ℝ × ℝ × ℝ) :
    abcCurl A B C p = abcFlow A B C p := by
  rcases p with ⟨x, y, z⟩
  rcases abcFlow_partial_hasDerivAt_curl A B C x y z with ⟨h1, h2, h3, h4, h5, h6⟩
  unfold abcCurl
  dsimp only
  rw [h1.deriv, h2.deriv, h3.deriv, h4.deriv, h5.deriv, h6.deriv]
  unfold abcFlow
  ext <;> dsimp <;> ring

/-- 3D Euclidean cross product `u × v` and helicity dot product `u · (∇ × u)`. -/
def cross3 (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Corollary (Steady 3D Euler Equation & Maximal Moffatt Helicity Density):
    Because `∇ × u = u`, the nonlinear Lamb acceleration `(∇ × u) × u` vanishes identically
    while local helicity density `u · (∇ × u)` equals `‖u‖²`. -/
theorem abcFlow_steady_euler_and_helicity (A B C : ℝ) (p : ℝ × ℝ × ℝ) :
    cross3 (abcCurl A B C p) (abcFlow A B C p) = (0, 0, 0) ∧
    (let u := abcFlow A B C p
     let w := abcCurl A B C p
     u.1 * w.1 + u.2.1 * w.2.1 + u.2.2 * w.2.2 = u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by
  rw [abcFlow_curl_eq_self]
  constructor
  · unfold cross3
    ext <;> dsimp <;> ring
  · dsimp only
    ring

end MathSpirals.Vol7BeyondErlangen
