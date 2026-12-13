/-
  Volume IV: Infinite-Dimensional & Hilbert-Space Spirals (Exhibits 21 - 23) in Lean 4 + Mathlib.
  1. von Neumann–Schoenberg (1941) & Kolmogorov (1940) screw lines (helices) in arbitrary
     real/complex Hilbert spaces (`InnerProductSpace`).
  2. Wiener & Fractional Brownian helices in `L²(Ω)` (`H = 1/2` orthogonal-increment right-angle law
     and Hurst self-similarity scaling).
  3. Schrödinger–Stone multi-eigenmode quantum unitary evolution on `ℓ²`.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

namespace MathSpirals.Vol4InfiniteDim

open scoped RealInnerProductSpace

-- ============================================================================
-- 21. Hilbert Space Screw Line / Helix (Kolmogorov 1940, von Neumann–Schoenberg 1941)
-- ============================================================================

/-- Definition of a von Neumann–Schoenberg screw line (helix) in a normed / Hilbert space `H`:
    a curve `f : ℝ → H` whose chord lengths are invariant under simultaneous time shifts. -/
def IsSchoenbergHelix {H : Type*} [SeminormedAddCommGroup H] (f : ℝ → H) : Prop :=
  ∀ h t s : ℝ, ‖f (t + h) - f (s + h)‖ = ‖f t - f s‖

/-- Theorem (Unitary 1-Parameter Group Orbits Are Schoenberg Helices):
    In any real or complex Hilbert / inner-product space `H`, if `U : ℝ → (H →ₗᵢ[𝕜] H)` is a
    1-parameter family of linear isometries satisfying `U(s + t) = U(s) ∘ U(t)`, then every
    orbit `f(t) = U(t) v₀` is a Schoenberg screw line of constant norm `‖v₀‖`. -/
theorem unitary_orbit_is_schoenberg_helix
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (U : ℝ → (H →ₗᵢ[𝕜] H))
    (hGroup : ∀ a b : ℝ, ∀ x : H, U (a + b) x = U a (U b x))
    (v₀ : H) :
    IsSchoenbergHelix (fun t => U t v₀) ∧ ∀ t : ℝ, ‖U t v₀‖ = ‖v₀‖ := by
  refine ⟨?_, fun t => (U t).norm_map v₀⟩
  intro h t s
  dsimp only
  have ht : U (t + h) v₀ = U h (U t v₀) := by rw [add_comm t h, hGroup]
  have hs : U (s + h) v₀ = U h (U s v₀) := by rw [add_comm s h, hGroup]
  rw [ht, hs, ← (U h).map_sub, (U h).norm_map]

-- ============================================================================
-- 22. Wiener & Fractional Brownian Helix in L²(Ω) (Wiener 1923, Kolmogorov 1940, Mandelbrot 1968)
-- ============================================================================

/-- Kolmogorov's Right-Angle Helix Theorem (`H = 1/2`):
    In any real Hilbert space `H` (such as `L²(Ω, ℙ)`), if a curve `B : ℝ → H` has
    orthogonal increments `⟪B t - B s, B s - B r⟫_ℝ = 0` for `r ≤ s ≤ t`, then the squared
    chord satisfies the exact Pythagorean helix law `‖B t - B r‖² = ‖B t - B s‖² + ‖B s - B r‖²`. -/
theorem wiener_orthogonal_increment_pythagoras
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : ℝ → H) {r s t : ℝ}
    (hOrth : ⟪B t - B s, B s - B r⟫ = 0) :
    ‖B t - B r‖ ^ 2 = ‖B t - B s‖ ^ 2 + ‖B s - B r‖ ^ 2 := by
  have hDecomp : B t - B r = (B t - B s) + (B s - B r) := by abel
  rw [hDecomp]
  have hNorm : ∀ x : H, ‖x‖ ^ 2 = ⟪x, x⟫ := fun x => by
    simpa using (norm_sq_eq_inner (𝕜 := ℝ) x)
  rw [hNorm, hNorm, hNorm]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (B t - B s) (B s - B r)]
  rw [hOrth]
  ring

/-- Fractional Brownian chord kernel `K_H(t, s) = |t - s|^H` (`H ∈ (0, 1)`) is both
    shift-invariant (hence a Schoenberg screw line!) and Hurst self-similar. -/
def fbmChordNorm (Hurst t s : ℝ) : ℝ := |t - s| ^ Hurst

theorem fbm_chord_shift_invariant (Hurst h t s : ℝ) :
    fbmChordNorm Hurst (t + h) (s + h) = fbmChordNorm Hurst t s := by
  unfold fbmChordNorm
  congr 1
  congr 1
  ring

theorem fbm_hurst_self_similarity (Hurst c t s : ℝ) :
    fbmChordNorm Hurst (c * t) (c * s) = |c| ^ Hurst * fbmChordNorm Hurst t s := by
  unfold fbmChordNorm
  have hsub : c * t - c * s = c * (t - s) := by ring
  rw [hsub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (t - s))]

-- ============================================================================
-- 23. Quantum Unitary Evolution Spiral (Schrödinger 1926, Marshall Stone 1932)
-- ============================================================================

/-- Spectral evolution of an `N`-eigenmode quantum state `ψ_k(t) = c_k exp(-i E_k t)` in `ℂ^N ⊂ ℓ²`. -/
def quantumState {N : ℕ} (c : Fin N → ℂ) (E : Fin N → ℝ) (t : ℝ) (k : Fin N) : ℂ :=
  c k * Complex.exp (-((E k * t : ℝ) * Complex.I))

/-- Theorem (Schrödinger Probability Conservation):
    `∑_k |ψ_k(t)|² = ∑_k |c_k|²` for all `t ∈ ℝ`. -/
theorem quantum_spiral_norm_conserved {N : ℕ} (c : Fin N → ℂ) (E : Fin N → ℝ) (t : ℝ) :
    (∑ k : Fin N, Complex.normSq (quantumState c E t k)) =
      ∑ k : Fin N, Complex.normSq (c k) := by
  apply Finset.sum_congr rfl
  intro k _
  unfold quantumState
  have habs : Complex.abs (Complex.exp (-((E k * t : ℝ) * Complex.I))) = 1 := by
    have : -((E k * t : ℝ) * Complex.I) = ((- (E k * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    exact Complex.abs_exp_ofReal_mul_I (-(E k * t))
  have hnsq : Complex.normSq (Complex.exp (-((E k * t : ℝ) * Complex.I))) = 1 := by
    rw [← Complex.sq_abs, habs, one_pow]
  rw [map_mul, hnsq, mul_one]

/-- Theorem (Quantum Trajectories Are Schoenberg Screw Lines):
    `∑_k |ψ_k(t + h) - ψ_k(s + h)|² = ∑_k |ψ_k(t) - ψ_k(s)|²` for all time shifts `h`. -/
theorem quantum_spiral_chord_stationary {N : ℕ} (c : Fin N → ℂ) (E : Fin N → ℝ) (h t s : ℝ) :
    (∑ k : Fin N, Complex.normSq (quantumState c E (t + h) k - quantumState c E (s + h) k)) =
      ∑ k : Fin N, Complex.normSq (quantumState c E t k - quantumState c E s k) := by
  apply Finset.sum_congr rfl
  intro k _
  unfold quantumState
  have hfactor :
      c k * Complex.exp (-((E k * (t + h) : ℝ) * Complex.I)) -
      c k * Complex.exp (-((E k * (s + h) : ℝ) * Complex.I)) =
        (c k * Complex.exp (-((E k * t : ℝ) * Complex.I)) -
         c k * Complex.exp (-((E k * s : ℝ) * Complex.I))) *
        Complex.exp (-((E k * h : ℝ) * Complex.I)) := by
    have ht : -((E k * (t + h) : ℝ) * Complex.I) =
        -((E k * t : ℝ) * Complex.I) + -((E k * h : ℝ) * Complex.I) := by push_cast; ring
    have hs : -((E k * (s + h) : ℝ) * Complex.I) =
        -((E k * s : ℝ) * Complex.I) + -((E k * h : ℝ) * Complex.I) := by push_cast; ring
    rw [ht, hs, Complex.exp_add, Complex.exp_add]
    ring
  rw [hfactor, map_mul]
  have habs : Complex.abs (Complex.exp (-((E k * h : ℝ) * Complex.I))) = 1 := by
    have : -((E k * h : ℝ) * Complex.I) = ((- (E k * h) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]
    exact Complex.abs_exp_ofReal_mul_I (-(E k * h))
  have hnsq : Complex.normSq (Complex.exp (-((E k * h : ℝ) * Complex.I))) = 1 := by
    rw [← Complex.sq_abs, habs, one_pow]
  rw [hnsq, mul_one]

end MathSpirals.Vol4InfiniteDim
