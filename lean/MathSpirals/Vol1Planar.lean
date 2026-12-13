/-
  Volume I: Planar & Complex Spirals (Exhibits 01 - 11) in Lean 4 + Mathlib.
  Real-analytic, calculus (`HasDerivAt`), number-theoretic, and complex conformal theorems.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Prime
import Mathlib.Tactic

noncomputable section

namespace MathSpirals.Vol1Planar

open Real

-- ============================================================================
-- 01. Archimedean Spiral: r(θ) = a + b·θ (Archimedes of Syracuse, c. 225 BC)
-- ============================================================================

def archimedeanR (a b θ : ℝ) : ℝ := a + b * θ

/-- Successive turnings of an Archimedean spiral have constant radial separation `2πb`. -/
theorem archimedean_turn_separation (a b θ : ℝ) :
    archimedeanR a b (θ + 2 * π) - archimedeanR a b θ = 2 * π * b := by
  unfold archimedeanR
  ring

/-- Constant radial growth rate `dr / dθ = b`. -/
theorem archimedean_hasDerivAt (a b θ : ℝ) :
    HasDerivAt (archimedeanR a b) b θ := by
  unfold archimedeanR
  simpa using ((hasDerivAt_id θ).const_mul b).const_add a

-- ============================================================================
-- 02. Fermat's Parabolic Spiral: r = ±a√θ (Pierre de Fermat, 1636)
-- ============================================================================

def fermatPosR (a θ : ℝ) : ℝ := a * Real.sqrt θ
def fermatNegR (a θ : ℝ) : ℝ := -(a * Real.sqrt θ)

/-- Both branches satisfy Fermat's parabolic polar equation `r² = a²θ` for `θ ≥ 0`. -/
theorem fermat_branches_satisfy_parabolic_eq (a : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    fermatPosR a θ ^ 2 = a ^ 2 * θ ∧ fermatNegR a θ ^ 2 = a ^ 2 * θ := by
  unfold fermatPosR fermatNegR
  constructor <;> simp [mul_pow, Real.sq_sqrt hθ]

/-- Equal-area annular sweep invariant underlying Vogel's 1979 sunflower phyllotaxis model. -/
theorem fermat_annular_sweep (a : ℝ) {θ Δ : ℝ} (hθ : 0 ≤ θ) (hΔ : 0 ≤ Δ) :
    fermatPosR a (θ + Δ) ^ 2 - fermatPosR a θ ^ 2 = a ^ 2 * Δ := by
  unfold fermatPosR
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hθ]
  ring

-- ============================================================================
-- 03. Hyperbolic Spiral: r(θ) = a / θ (Pierre Varignon, 1704)
-- ============================================================================

def hyperbolicR (a θ : ℝ) : ℝ := a / θ

theorem hyperbolic_polar_product (a : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    hyperbolicR a θ * θ = a := by
  unfold hyperbolicR
  exact div_mul_cancel₀ a hθ

/-- Infinitesimal foundation of the horizontal asymptote `y = r(θ) sin θ → a` as `θ → 0`:
    `d/dθ (a · sin θ)|_{θ=0} = a`. -/
theorem hyperbolic_asymptote_slope (a : ℝ) :
    HasDerivAt (fun θ : ℝ => a * Real.sin θ) a 0 := by
  convert (Real.hasDerivAt_sin 0).const_mul a using 1
  simp

-- ============================================================================
-- 04. Lituus Spiral: r(θ) = a / √θ (Roger Cotes, 1722)
-- ============================================================================

def lituusR (a θ : ℝ) : ℝ := a / Real.sqrt θ

/-- Constant circular-sector invariant `r(θ)² · θ = a²` for all `θ > 0`. -/
theorem lituus_sector_invariant (a : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    lituusR a θ ^ 2 * θ = a ^ 2 := by
  unfold lituusR
  rw [div_pow, Real.sq_sqrt hθ.le]
  exact div_mul_cancel₀ (a ^ 2) hθ.ne'

-- ============================================================================
-- 05. Logarithmic Spiral (Spira Mirabilis): r(θ) = a · exp(bθ)
--     (Descartes 1638, Torricelli 1645, Jacob Bernoulli 1692)
-- ============================================================================

def logarithmicR (a b θ : ℝ) : ℝ := a * Real.exp (b * θ)

/-- Bernoulli's self-similarity law: angular rotation by `α` equals radial scaling by `exp(bα)`. -/
theorem logarithmic_self_similarity (a b θ α : ℝ) :
    logarithmicR a b (θ + α) = Real.exp (b * α) * logarithmicR a b θ := by
  unfold logarithmicR
  rw [mul_add, Real.exp_add]
  ring

/-- Descartes's equiangular property via real calculus: `r'(θ) = b · r(θ)` everywhere. -/
theorem logarithmic_hasDerivAt (a b θ : ℝ) :
    HasDerivAt (logarithmicR a b) (b * logarithmicR a b θ) θ := by
  unfold logarithmicR
  have h1 : HasDerivAt (fun t : ℝ => b * t) b θ := by
    simpa using (hasDerivAt_id θ).const_mul b
  convert (h1.exp.const_mul a) using 1
  ring

-- ============================================================================
-- 06. Golden & Fibonacci Spiral: φ = (1 + √5) / 2 (Fibonacci 1202, Binet 1843)
-- ============================================================================

def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Defining quadratic equation `φ² = φ + 1` of the golden ratio. -/
theorem goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  unfold goldenRatio
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  calc
    ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
    _ = (1 + 2 * Real.sqrt 5 + 5) / 4 := by rw [h5]
    _ = (1 + Real.sqrt 5) / 2 + 1 := by ring

theorem goldenRatio_pos : 0 < goldenRatio := by
  unfold goldenRatio
  positivity

def goldenSpiralR (a θ : ℝ) : ℝ :=
  a * Real.exp ((2 * Real.log goldenRatio / π) * θ)

/-- Every quarter-turn (`Δθ = π / 2`) scales the golden spiral by exactly `φ`. -/
theorem goldenSpiral_quarter_turn (a θ : ℝ) :
    goldenSpiralR a (θ + π / 2) = goldenRatio * goldenSpiralR a θ := by
  unfold goldenSpiralR
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hexp :
      (2 * Real.log goldenRatio / π) * (θ + π / 2) =
        (2 * Real.log goldenRatio / π) * θ + Real.log goldenRatio := by
    field_simp [hpi]
    ring
  rw [hexp, Real.exp_add, Real.exp_log goldenRatio_pos]
  ring

-- ============================================================================
-- 07. Euler / Cornu Clothoid (Bernoulli 1694, Euler 1744, Fresnel 1818, Cornu 1874)
-- ============================================================================

def clothoidTangentAngle (a s : ℝ) : ℝ := (1 / 2 : ℝ) * a * s ^ 2

/-- Intrinsic Cesàro equation of the Euler clothoid: `κ(s) = dψ/ds = a · s`. -/
theorem clothoid_curvature_hasDerivAt (a s : ℝ) :
    HasDerivAt (clothoidTangentAngle a) (a * s) s := by
  unfold clothoidTangentAngle
  convert ((hasDerivAt_pow 2 s).const_mul ((1 / 2 : ℝ) * a)) using 1
  ring

/-- Unit arc-length speed of the Fresnel integrand `(cos(a s² / 2), sin(a s² / 2))`. -/
theorem clothoid_fresnel_unit_speed (a s : ℝ) :
    Real.cos (clothoidTangentAngle a s) ^ 2 + Real.sin (clothoidTangentAngle a s) ^ 2 = 1 := by
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq _

-- ============================================================================
-- 08. Cotes's Central-Force Spiral (Newton 1687, Roger Cotes 1722)
-- ============================================================================

/-- Cotes trigonometric regime `u(θ) = A cos(kθ)` satisfies Binet's `u''(θ) + k² u(θ) = 0`. -/
theorem cotes_cos_binet_first_deriv (A k θ : ℝ) :
    HasDerivAt (fun t : ℝ => A * Real.cos (k * t)) (-(A * k * Real.sin (k * θ))) θ := by
  have hk : HasDerivAt (fun t : ℝ => k * t) k θ := by
    simpa using (hasDerivAt_id θ).const_mul k
  convert (hk.cos.const_mul A) using 1
  ring

theorem cotes_cos_binet_second_deriv (A k θ : ℝ) :
    HasDerivAt (fun t : ℝ => -(A * k * Real.sin (k * t))) (-(k ^ 2 * (A * Real.cos (k * θ)))) θ := by
  have hk : HasDerivAt (fun t : ℝ => k * t) k θ := by
    simpa using (hasDerivAt_id θ).const_mul k
  convert ((hk.sin.const_mul (A * k)).neg) using 1
  ring

-- ============================================================================
-- 09. Spiral of Theodorus (Theodorus of Cyrene, c. 5th c. BC)
-- ============================================================================

def theodorusR (n : ℕ) : ℝ := Real.sqrt n

/-- Right-triangle Pythagorean step `r_n² + 1² = r_{n+1}²`. -/
theorem theodorus_pythagorean_step (n : ℕ) :
    theodorusR n ^ 2 + 1 ^ 2 = theodorusR (n + 1) ^ 2 := by
  unfold theodorusR
  rw [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg (n + 1))]
  push_cast
  ring

-- ============================================================================
-- 10. Ulam Prime Spiral (Stanislaw Ulam, 1963)
-- ============================================================================

def ulamShellMax (k : ℕ) : ℕ := (2 * k + 1) ^ 2

/-- Shell perimeter increment: the `(k+1)`-th square ring adds `8(k+1)` lattice sites. -/
theorem ulam_shell_perimeter (k : ℕ) :
    ulamShellMax k + 8 * (k + 1) = ulamShellMax (k + 1) := by
  unfold ulamShellMax
  ring

/-- Euler's prime-rich quadratic diagonal `n² + n + 41` produces primes for `n = 0, 1, 2, 3, 4`. -/
theorem ulam_euler_diagonal_primes :
    Nat.Prime (0 ^ 2 + 0 + 41) ∧
    Nat.Prime (1 ^ 2 + 1 + 41) ∧
    Nat.Prime (2 ^ 2 + 2 + 41) ∧
    Nat.Prime (3 ^ 2 + 3 + 41) ∧
    Nat.Prime (4 ^ 2 + 4 + 41) := by
  norm_num

-- ============================================================================
-- 11. Möbius Loxodromic Spiral & Smith Chart (Möbius 1855, Phillip H. Smith 1939)
-- ============================================================================

/-- Fundamental algebraic identity of the Smith Chart reflection map `Γ(z) = (z - 1)/(z + 1)`:
    `|z + 1|² - |z - 1|² = 4 · Re(z)`. -/
theorem smith_chart_normSq_diff (z : ℂ) :
    Complex.normSq (z + 1) - Complex.normSq (z - 1) = 4 * z.re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
             Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- Conformal half-plane theorem of the Smith Chart:
    a passive impedance has positive resistance (`Re(z) > 0`) if and only if its reflection
    coefficient lies strictly inside the open unit disk (`|z - 1|² < |z + 1|²`). -/
theorem smith_chart_passive_iff_unit_disk (z : ℂ) :
    0 < z.re ↔ Complex.normSq (z - 1) < Complex.normSq (z + 1) := by
  have h := smith_chart_normSq_diff z
  constructor <;> intro hz <;> linarith

end MathSpirals.Vol1Planar
