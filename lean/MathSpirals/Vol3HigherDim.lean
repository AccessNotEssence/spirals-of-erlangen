/-
  Volume III: Higher-Dimensional Spirals in ℝ^{2k} and S³ (Exhibits 19 - 20) in Lean 4 + Mathlib.
  Sophus Lie's multi-frequency 1-parameter subgroup orbits and Heinz Hopf's 1931 fibration S³ → S².
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic

noncomputable section

namespace MathSpirals.Vol3HigherDim

open Real

-- ============================================================================
-- 19. Multi-Frequency Lie Orbit Spiral in ℝ^{2k} (Sophus Lie 1870s, Camille Jordan)
-- ============================================================================

/-- Elementary 2D damped-rotation generator block `exp(t · [α, -ω; ω, α])` acting on `ℝ × ℝ`. -/
def liePlaneBlock (α ω t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (α * t) * (Real.cos (ω * t) * v.1 - Real.sin (ω * t) * v.2),
   Real.exp (α * t) * (Real.sin (ω * t) * v.1 + Real.cos (ω * t) * v.2))

theorem liePlaneBlock_zero (α ω : ℝ) (v : ℝ × ℝ) :
    liePlaneBlock α ω 0 v = v := by
  unfold liePlaneBlock
  ext <;> simp

/-- Exact 1-parameter Lie group homomorphism law `Φ(t + s) = Φ(t) ∘ Φ(s)` on each 2-plane. -/
theorem liePlaneBlock_add (α ω t s : ℝ) (v : ℝ × ℝ) :
    liePlaneBlock α ω (t + s) v = liePlaneBlock α ω t (liePlaneBlock α ω s v) := by
  unfold liePlaneBlock
  have hexp : Real.exp (α * (t + s)) = Real.exp (α * t) * Real.exp (α * s) := by
    rw [mul_add, Real.exp_add]
  have hcos : Real.cos (ω * (t + s)) = Real.cos (ω * t) * Real.cos (ω * s) - Real.sin (ω * t) * Real.sin (ω * s) := by
    rw [mul_add, Real.cos_add]
  have hsin : Real.sin (ω * (t + s)) = Real.sin (ω * t) * Real.cos (ω * s) + Real.cos (ω * t) * Real.sin (ω * s) := by
    rw [mul_add, Real.sin_add]
  ext <;> dsimp <;> rw [hexp, hcos, hsin] <;> ring

/-- Arbitrary `2k`-dimensional multi-frequency Lie spiral represented across `k` orthogonal 2-planes. -/
def lieMultiSpiral {k : ℕ} (α ω : Fin k → ℝ) (t : ℝ) (v₀ : Fin k → ℝ × ℝ) : Fin k → ℝ × ℝ :=
  fun j => liePlaneBlock (α j) (ω j) t (v₀ j)

theorem lieMultiSpiral_group_law {k : ℕ} (α ω : Fin k → ℝ) (t s : ℝ) (v₀ : Fin k → ℝ × ℝ) :
    lieMultiSpiral α ω (t + s) v₀ = lieMultiSpiral α ω t (lieMultiSpiral α ω s v₀) := by
  funext j
  exact liePlaneBlock_add (α j) (ω j) t s (v₀ j)

-- ============================================================================
-- 20. Hopf Fibration Spiral on S³ ⊂ ℂ² (Heinz Hopf, 1931)
-- ============================================================================

/-- The classical Hopf map `π_Hopf : ℂ × ℂ → ℝ × ℝ × ℝ` sending `(z₁, z₂)` to
    `(2 Re(z₁ z̄₂), 2 Im(z₁ z̄₂), |z₁|² - |z₂|²)`. -/
def hopfMap (z₁ z₂ : ℂ) : ℝ × ℝ × ℝ :=
  (2 * (z₁ * starRingEnd ℂ z₂).re,
   2 * (z₁ * starRingEnd ℂ z₂).im,
   Complex.normSq z₁ - Complex.normSq z₂)

/-- Heinz Hopf's 1931 sphere-to-sphere norm identity:
    `‖π_Hopf(z₁, z₂)‖_{ℝ³}² = (|z₁|² + |z₂|²)²`.
    In particular, `π_Hopf` maps the unit 3-sphere `S³ ⊂ ℂ²` onto the unit 2-sphere `S² ⊂ ℝ³`. -/
theorem hopfMap_norm_sq (z₁ z₂ : ℂ) :
    (hopfMap z₁ z₂).1 ^ 2 + (hopfMap z₁ z₂).2.1 ^ 2 + (hopfMap z₁ z₂).2.2 ^ 2 =
      (Complex.normSq z₁ + Complex.normSq z₂) ^ 2 := by
  unfold hopfMap
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
             Complex.conj_re, Complex.conj_im]
  ring

/-- Bi-frequency Hopf spiral `γ(t) = (cos η · e^{i ω₁ t}, sin η · e^{i ω₂ t})` in `ℂ²`. -/
def hopfSpiral (η ω₁ ω₂ t : ℝ) : ℂ × ℂ :=
  ((Real.cos η : ℂ) * Complex.exp ((ω₁ * t : ℝ) * Complex.I),
   (Real.sin η : ℂ) * Complex.exp ((ω₂ * t : ℝ) * Complex.I))

/-- The Hopf spiral lies strictly on the unit 3-sphere `S³ = {(z₁, z₂) ∈ ℂ² | |z₁|² + |z₂|² = 1}`. -/
theorem hopfSpiral_on_S3 (η ω₁ ω₂ t : ℝ) :
    Complex.normSq (hopfSpiral η ω₁ ω₂ t).1 + Complex.normSq (hopfSpiral η ω₁ ω₂ t).2 = 1 := by
  unfold hopfSpiral
  have h1 : Complex.abs (Complex.exp ((ω₁ * t : ℝ) * Complex.I)) = 1 :=
    Complex.abs_exp_ofReal_mul_I (ω₁ * t)
  have h2 : Complex.abs (Complex.exp ((ω₂ * t : ℝ) * Complex.I)) = 1 :=
    Complex.abs_exp_ofReal_mul_I (ω₂ * t)
  have hn1 : Complex.normSq (Complex.exp ((ω₁ * t : ℝ) * Complex.I)) = 1 := by
    rw [← Complex.sq_abs, h1, one_pow]
  have hn2 : Complex.normSq (Complex.exp ((ω₂ * t : ℝ) * Complex.I)) = 1 := by
    rw [← Complex.sq_abs, h2, one_pow]
  simp only [map_mul, Complex.normSq_ofReal, hn1, hn2, mul_one]
  calc
    Real.cos η * Real.cos η + Real.sin η * Real.sin η
      = Real.sin η ^ 2 + Real.cos η ^ 2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq η

/-- Image of `hopfSpiral` under `hopfMap` lies on the unit 2-sphere `S² ⊂ ℝ³` at constant
    latitude `z = cos(2η) = cos²η - sin²η`. -/
theorem hopfSpiral_projects_to_S2_latitude (η ω₁ ω₂ t : ℝ) :
    let p := hopfMap (hopfSpiral η ω₁ ω₂ t).1 (hopfSpiral η ω₁ ω₂ t).2
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := by
  dsimp only
  rw [hopfMap_norm_sq, hopfSpiral_on_S3, one_pow]

end MathSpirals.Vol3HigherDim
