/-
  Volume II: 3D Space Spirals & Helices (Exhibits 12 - 18) in Lean 4 + Mathlib.
  Frenet-Serret circular helix invariants, Lancret's theorem via differentiation,
  Nunes-Mercator spherical loxodrome on S², conical & toroidal spirals, DNA double helix,
  and Crick-Pauling superhelices.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

noncomputable section

namespace MathSpirals.Vol2Space

open Real

-- ============================================================================
-- 12. Circular Helix (Apollonius c. 200 BC, Frenet 1847, Serret 1851)
-- ============================================================================

def circularHelix (R h t : ℝ) : ℝ × ℝ × ℝ :=
  (R * Real.cos t, R * Real.sin t, h * t)

def circularHelixVel (R h t : ℝ) : ℝ × ℝ × ℝ :=
  (-(R * Real.sin t), R * Real.cos t, h)

/-- Componentwise differentiation of the circular helix `γ(t) = (R cos t, R sin t, h t)`. -/
theorem circularHelix_deriv_coords (R h t : ℝ) :
    HasDerivAt (fun s => (circularHelix R h s).1) (circularHelixVel R h t).1 t ∧
    HasDerivAt (fun s => (circularHelix R h s).2.1) (circularHelixVel R h t).2.1 t ∧
    HasDerivAt (fun s => (circularHelix R h s).2.2) (circularHelixVel R h t).2.2 t := by
  refine ⟨?_, ?_, ?_⟩
  · unfold circularHelix circularHelixVel
    convert (Real.hasDerivAt_cos t).const_mul R using 1
    ring
  · unfold circularHelix circularHelixVel
    simpa using (Real.hasDerivAt_sin t).const_mul R
  · unfold circularHelix circularHelixVel
    simpa using (hasDerivAt_id t).const_mul h

/-- Constant Euclidean speed squared `‖γ'(t)‖² = R² + h²`. -/
theorem circularHelix_speed_sq (R h t : ℝ) :
    (circularHelixVel R h t).1 ^ 2 +
    (circularHelixVel R h t).2.1 ^ 2 +
    (circularHelixVel R h t).2.2 ^ 2 = R ^ 2 + h ^ 2 := by
  unfold circularHelixVel
  calc
    (-(R * Real.sin t)) ^ 2 + (R * Real.cos t) ^ 2 + h ^ 2
      = R ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + h ^ 2 := by ring
    _ = R ^ 2 * 1 + h ^ 2 := by rw [Real.sin_sq_add_cos_sq]
    _ = R ^ 2 + h ^ 2 := by ring

/-- Constant Frenet curvature `κ = |R| / (R² + h²)` and torsion `τ = h / (R² + h²)` ratio. -/
def helixCurvature (R h : ℝ) : ℝ := R / (R ^ 2 + h ^ 2)
def helixTorsion (R h : ℝ) : ℝ := h / (R ^ 2 + h ^ 2)

theorem circularHelix_torsion_over_curvature {R h : ℝ} (hR : R ≠ 0) :
    helixTorsion R h / helixCurvature R h = h / R := by
  unfold helixTorsion helixCurvature
  have hpos : R ^ 2 + h ^ 2 ≠ 0 := by
    have : 0 < R ^ 2 := sq_pos_of_ne_zero hR
    positivity
  field_simp [hR, hpos]

-- ============================================================================
-- 13. Generalized Helix / Lancret Curve (Lancret 1802, Saint-Venant 1845)
-- ============================================================================

/-- Calculus core of Lancret's Theorem:
    If the unit tangent `T(s)` makes a constant angle with a fixed axis `u`
    (`⟨T(s), u⟩ = cos α`) and satisfies Frenet's first equation `T'(s) = κ(s) N(s)`
    with `κ(s) ≠ 0`, then the principal normal `N(s)` is strictly orthogonal to `u`! -/
theorem lancret_principal_normal_orthogonal
    (T₁ T₂ T₃ N₁ N₂ N₃ : ℝ → ℝ) (κ u₁ u₂ u₃ cosα s : ℝ)
    (hκ : κ ≠ 0)
    (hFrenet₁ : HasDerivAt T₁ (κ * N₁ s) s)
    (hFrenet₂ : HasDerivAt T₂ (κ * N₂ s) s)
    (hFrenet₃ : HasDerivAt T₃ (κ * N₃ s) s)
    (hConstSlope : ∀ t, T₁ t * u₁ + T₂ t * u₂ + T₃ t * u₃ = cosα) :
    N₁ s * u₁ + N₂ s * u₂ + N₃ s * u₃ = 0 := by
  have hLHS : HasDerivAt (fun t => T₁ t * u₁ + T₂ t * u₂ + T₃ t * u₃)
      (κ * (N₁ s * u₁ + N₂ s * u₂ + N₃ s * u₃)) s := by
    convert ((hFrenet₁.mul_const u₁).add (hFrenet₂.mul_const u₂)).add
      (hFrenet₃.mul_const u₃) using 1
    ring
  have hEq : (fun t => T₁ t * u₁ + T₂ t * u₂ + T₃ t * u₃) = fun _ => cosα :=
    funext hConstSlope
  rw [hEq] at hLHS
  have hZero : HasDerivAt (fun _ : ℝ => cosα) 0 s := hasDerivAt_const s cosα
  have hProdZero : κ * (N₁ s * u₁ + N₂ s * u₂ + N₃ s * u₃) = 0 :=
    hLHS.unique hZero
  exact (mul_eq_zero.mp hProdZero).resolve_left hκ

-- ============================================================================
-- 14. Spherical Loxodrome / Rhumb Line (Pedro Nunes 1537, Mercator 1569)
-- ============================================================================

def sech (u : ℝ) : ℝ := (Real.cosh u)⁻¹

def sphericalLoxodrome (k θ : ℝ) : ℝ × ℝ × ℝ :=
  (sech (k * θ) * Real.cos θ, sech (k * θ) * Real.sin θ, Real.tanh (k * θ))

/-- Fundamental identity `sech²(u) + tanh²(u) = 1` on `ℝ`. -/
theorem sech_sq_add_tanh_sq (u : ℝ) : sech u ^ 2 + Real.tanh u ^ 2 = 1 := by
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  field_simp [hc]
  linarith [Real.cosh_sq_sub_sinh_sq u]

/-- The spherical loxodrome lies identically on the unit 2-sphere `S² ⊂ ℝ³`. -/
theorem sphericalLoxodrome_on_unit_sphere (k θ : ℝ) :
    (sphericalLoxodrome k θ).1 ^ 2 +
    (sphericalLoxodrome k θ).2.1 ^ 2 +
    (sphericalLoxodrome k θ).2.2 ^ 2 = 1 := by
  unfold sphericalLoxodrome
  calc
    (sech (k * θ) * Real.cos θ) ^ 2 + (sech (k * θ) * Real.sin θ) ^ 2 + Real.tanh (k * θ) ^ 2
      = sech (k * θ) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + Real.tanh (k * θ) ^ 2 := by ring
    _ = sech (k * θ) ^ 2 * 1 + Real.tanh (k * θ) ^ 2 := by rw [Real.sin_sq_add_cos_sq]
    _ = sech (k * θ) ^ 2 + Real.tanh (k * θ) ^ 2 := by ring
    _ = 1 := sech_sq_add_tanh_sq (k * θ)

-- ============================================================================
-- 15. Conical Spiral (Pappus c. 340 AD, Torricelli 1644)
-- ============================================================================

def conicalSpiral (c : ℝ) (r : ℝ → ℝ) (θ : ℝ) : ℝ × ℝ × ℝ :=
  (r θ * Real.cos θ, r θ * Real.sin θ, c * r θ)

theorem conicalSpiral_on_cone (c : ℝ) (r : ℝ → ℝ) (θ : ℝ) :
    c ^ 2 * ((conicalSpiral c r θ).1 ^ 2 + (conicalSpiral c r θ).2.1 ^ 2) =
      (conicalSpiral c r θ).2.2 ^ 2 := by
  unfold conicalSpiral
  calc
    c ^ 2 * ((r θ * Real.cos θ) ^ 2 + (r θ * Real.sin θ) ^ 2)
      = c ^ 2 * (r θ ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by ring
    _ = c ^ 2 * (r θ ^ 2 * 1) := by rw [Real.sin_sq_add_cos_sq]
    _ = (c * r θ) ^ 2 := by ring

-- ============================================================================
-- 16. (p, q)-Toroidal Spiral & Torus Knot (Poincaré, Wirtinger, Dehn)
-- ============================================================================

def toroidalSpiral (R r p q t : ℝ) : ℝ × ℝ × ℝ :=
  ((R + r * Real.cos (q * t)) * Real.cos (p * t),
   (R + r * Real.cos (q * t)) * Real.sin (p * t),
   r * Real.sin (q * t))

/-- Every `(p, q)`-toroidal spiral satisfies the quartic torus surface invariant
    `(x² + y² + z² + R² - r²)² = 4 R² (x² + y²)`. -/
theorem toroidalSpiral_quartic_torus_eq (R r p q t : ℝ) :
    let pt := toroidalSpiral R r p q t
    (pt.1 ^ 2 + pt.2.1 ^ 2 + pt.2.2 ^ 2 + R ^ 2 - r ^ 2) ^ 2 =
      4 * R ^ 2 * (pt.1 ^ 2 + pt.2.1 ^ 2) := by
  dsimp only
  unfold toroidalSpiral
  have hp : Real.sin (p * t) ^ 2 + Real.cos (p * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hq : Real.sin (q * t) ^ 2 + Real.cos (q * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hxy : ((R + r * Real.cos (q * t)) * Real.cos (p * t)) ^ 2 +
             ((R + r * Real.cos (q * t)) * Real.sin (p * t)) ^ 2 =
             (R + r * Real.cos (q * t)) ^ 2 := by
    calc
      ((R + r * Real.cos (q * t)) * Real.cos (p * t)) ^ 2 +
          ((R + r * Real.cos (q * t)) * Real.sin (p * t)) ^ 2
        = (R + r * Real.cos (q * t)) ^ 2 * (Real.sin (p * t) ^ 2 + Real.cos (p * t) ^ 2) := by ring
      _ = (R + r * Real.cos (q * t)) ^ 2 := by rw [hp]; ring
  rw [hxy]
  have hz : (r * Real.sin (q * t)) ^ 2 = r ^ 2 * (1 - Real.cos (q * t) ^ 2) := by
    have : Real.sin (q * t) ^ 2 = 1 - Real.cos (q * t) ^ 2 := by linarith [hq]
    rw [mul_pow, this]
  rw [hz]
  ring

-- ============================================================================
-- 17. DNA Antiparallel Double Helix (Franklin, Watson & Crick, 1953)
-- ============================================================================

def dnaStrand1 (R h t : ℝ) : ℝ × ℝ × ℝ := (R * Real.cos t, R * Real.sin t, h * t)
def dnaStrand2 (R h Δφ t : ℝ) : ℝ × ℝ × ℝ := (R * Real.cos (t + Δφ), R * Real.sin (t + Δφ), h * t)

/-- Base-pair rung length invariant of the double helix:
    the squared Euclidean distance between coaxial strands separated by groove angle `Δφ`
    is identically `2 R² (1 - cos Δφ)` for all `t`. -/
theorem dna_interstrand_chord_sq (R h Δφ t : ℝ) :
    ((dnaStrand2 R h Δφ t).1 - (dnaStrand1 R h t).1) ^ 2 +
    ((dnaStrand2 R h Δφ t).2.1 - (dnaStrand1 R h t).2.1) ^ 2 +
    ((dnaStrand2 R h Δφ t).2.2 - (dnaStrand1 R h t).2.2) ^ 2 =
      2 * R ^ 2 * (1 - Real.cos Δφ) := by
  unfold dnaStrand1 dnaStrand2
  have h1 : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have h2 : Real.sin (t + Δφ) ^ 2 + Real.cos (t + Δφ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t + Δφ)
  have hcos : Real.cos (t + Δφ) * Real.cos t + Real.sin (t + Δφ) * Real.sin t = Real.cos Δφ := by
    have := Real.cos_sub (t + Δφ) t
    simpa [add_sub_cancel_left] using this.symm
  calc
    (R * Real.cos (t + Δφ) - R * Real.cos t) ^ 2 +
        (R * Real.sin (t + Δφ) - R * Real.sin t) ^ 2 + (h * t - h * t) ^ 2
      = R ^ 2 * ((Real.sin (t + Δφ) ^ 2 + Real.cos (t + Δφ) ^ 2) +
                 (Real.sin t ^ 2 + Real.cos t ^ 2) -
                 2 * (Real.cos (t + Δφ) * Real.cos t + Real.sin (t + Δφ) * Real.sin t)) := by ring
    _ = 2 * R ^ 2 * (1 - Real.cos Δφ) := by rw [h1, h2, hcos]; ring

-- ============================================================================
-- 18. Superhelix / Coiled Coil (Francis Crick & Linus Pauling, 1953)
-- ============================================================================

/-- If `(N, B)` is an orthonormal normal-binormal frame in `ℝ³`, the secondary helical
    offset `a cos(ωt) N + a sin(ωt) B` maintains constant tubular radius `a²` around the core. -/
theorem superhelix_tubular_radius_sq
    (N₁ N₂ N₃ B₁ B₂ B₃ a ω t : ℝ)
    (hN : N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2 = 1)
    (hB : B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2 = 1)
    (hNB : N₁ * B₁ + N₂ * B₂ + N₃ * B₃ = 0) :
    (a * Real.cos (ω * t) * N₁ + a * Real.sin (ω * t) * B₁) ^ 2 +
    (a * Real.cos (ω * t) * N₂ + a * Real.sin (ω * t) * B₂) ^ 2 +
    (a * Real.cos (ω * t) * N₃ + a * Real.sin (ω * t) * B₃) ^ 2 = a ^ 2 := by
  have htrig : Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  calc
    (a * Real.cos (ω * t) * N₁ + a * Real.sin (ω * t) * B₁) ^ 2 +
    (a * Real.cos (ω * t) * N₂ + a * Real.sin (ω * t) * B₂) ^ 2 +
    (a * Real.cos (ω * t) * N₃ + a * Real.sin (ω * t) * B₃) ^ 2
      = a ^ 2 * Real.cos (ω * t) ^ 2 * (N₁ ^ 2 + N₂ ^ 2 + N₃ ^ 2) +
        a ^ 2 * Real.sin (ω * t) ^ 2 * (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2) +
        2 * a ^ 2 * Real.cos (ω * t) * Real.sin (ω * t) * (N₁ * B₁ + N₂ * B₂ + N₃ * B₃) := by ring
    _ = a ^ 2 * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by rw [hN, hB, hNB]; ring
    _ = a ^ 2 := by rw [htrig]; ring

end MathSpirals.Vol2Space
