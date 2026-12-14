/-
  Volume VI: Grand Unification & Dualities of Mathematical Spirals in Lean 4 + Mathlib.
  1. Theorem Set I   : Steiner–Magnus–Bellavitis Circle Inversion Dualities (`r ↦ 1/r`)
  2. Theorem Set II  : Edmond Halley's 1696 Stereographic Bridge (`S²` Loxodrome → 2D Log Spiral)
  3. Theorem Set III : Ernesto Cesàro's 1896 Intrinsic Curvature Spectrum (`κ(s) = a s^m`)
  4. Theorem Set IV  : Felix Klein's Erlangen Program & Sophus Lie's 1-Parameter Subgroup Orbits
  5. Theorem Set V   : Emmy Noether's 1918 Conservation Theorem (`SO(2) ⟹ J_z`, 3D Helical `SE(3) ⟹ J_z + h P_z`)
  6. Theorem Set VI  : Poincaré–Thurston Heisenberg `Nil` Non-Abelian Spiral Group Law
-/
import MathSpirals.Vol1Planar
import MathSpirals.Vol2Space
import MathSpirals.Vol3HigherDim
import MathSpirals.Vol4InfiniteDim
import MathSpirals.Vol5GodelCTC
import MathSpirals.Vol7BeyondErlangen

noncomputable section

namespace MathSpirals.Vol6Unification

open Real
open MathSpirals.Vol1Planar
open MathSpirals.Vol2Space

-- ============================================================================
-- Theorem Set I: Steiner–Magnus–Bellavitis Circle Inversion Duality (r ↦ r⁻¹)
-- ============================================================================

def circleInvert (r : ℝ) : ℝ := r⁻¹

theorem circleInvert_involution (r : ℝ) : circleInvert (circleInvert r) = r :=
  inv_inv r

/-- Circle inversion maps the pure Archimedean spiral `r = b·θ` onto the Hyperbolic spiral `(1/b)/θ`. -/
theorem archimedean_hyperbolic_duality (b θ : ℝ) :
    circleInvert (archimedeanR 0 b θ) = hyperbolicR b⁻¹ θ := by
  unfold circleInvert archimedeanR hyperbolicR
  rw [zero_add, mul_inv, div_eq_mul_inv]

/-- Circle inversion maps Fermat's branch `a√θ` (`θ > 0`) onto the Lituus spiral `(1/a)/√θ`. -/
theorem fermat_lituus_duality (a θ : ℝ) :
    circleInvert (fermatPosR a θ) = lituusR a⁻¹ θ := by
  unfold circleInvert fermatPosR lituusR
  rw [mul_inv, div_eq_mul_inv]

/-- Jacob Bernoulli's *Eadem mutata resurgo* (1692):
    circle inversion maps the Logarithmic Spiral `a exp(bθ)` onto the Logarithmic Spiral
    `a⁻¹ exp((-b)θ)` of opposite chirality! -/
theorem logarithmic_self_duality (a b θ : ℝ) :
    circleInvert (logarithmicR a b θ) = logarithmicR a⁻¹ (-b) θ := by
  unfold circleInvert logarithmicR
  rw [mul_inv, ← Real.exp_neg, neg_mul]

-- ============================================================================
-- Theorem Set II: Edmond Halley's Stereographic Bridge (1696)
--   3D Spherical Loxodrome  ──(North-Pole Stereographic Projection)──▶  2D Logarithmic Spiral
-- ============================================================================

/-- North-pole stereographic projection `π_N : S² \ {(0,0,1)} → ℝ²`. -/
def stereographicNorth (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (1 - p.2.2), p.2.1 / (1 - p.2.2))

/-- Analytic core of Halley's 1696 theorem: `sech(u) / (1 - tanh(u)) = exp(u)` for all `u ∈ ℝ`. -/
theorem sech_div_one_sub_tanh (u : ℝ) :
    sech u / (1 - Real.tanh u) = Real.exp u := by
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hsub : 1 - Real.sinh u / Real.cosh u = Real.exp (-u) / Real.cosh u := by
    rw [one_sub_div hc, Real.cosh_sub_sinh]
  rw [hsub]
  have hexp : Real.exp (-u) ≠ 0 := (Real.exp_pos (-u)).ne'
  calc
    (Real.cosh u)⁻¹ / (Real.exp (-u) / Real.cosh u)
      = (Real.exp (-u))⁻¹ := by field_simp [hc, hexp]
    _ = Real.exp u := by rw [Real.exp_neg, inv_inv]

/-- **Edmond Halley's Theorem (1696)**:
    Stereographically projecting the 3D Spherical Loxodrome `(sech(kθ)cos θ, sech(kθ)sin θ, tanh(kθ))`
    from the north pole onto the equatorial plane yields the exact 2D Logarithmic Spiral
    `(exp(kθ) cos θ, exp(kθ) sin θ)`! -/
theorem halley_loxodrome_projects_to_logarithmic_spiral (k θ : ℝ) :
    stereographicNorth (sphericalLoxodrome k θ) =
      (logarithmicR 1 k θ * Real.cos θ, logarithmicR 1 k θ * Real.sin θ) := by
  unfold stereographicNorth sphericalLoxodrome logarithmicR
  have hbridge := sech_div_one_sub_tanh (k * θ)
  ext <;> dsimp
  · calc
      sech (k * θ) * Real.cos θ / (1 - Real.tanh (k * θ))
        = (sech (k * θ) / (1 - Real.tanh (k * θ))) * Real.cos θ := by ring
      _ = 1 * Real.exp (k * θ) * Real.cos θ := by rw [hbridge]; ring
  · calc
      sech (k * θ) * Real.sin θ / (1 - Real.tanh (k * θ))
        = (sech (k * θ) / (1 - Real.tanh (k * θ))) * Real.sin θ := by ring
      _ = 1 * Real.exp (k * θ) * Real.sin θ := by rw [hbridge]; ring

-- ============================================================================
-- Theorem Set III: Ernesto Cesàro's Intrinsic Curvature Spectrum (1896)
--   κ(s) = a · s^m   unifying Circles/Helices (m = 0), Clothoids (m = 1), Log Spirals (m = -1)
-- ============================================================================

def cesaroCurvature (a : ℝ) (m : ℤ) (s : ℝ) : ℝ := a * s ^ m

theorem cesaro_spectrum_classification (a : ℝ) {s : ℝ} (hs : s ≠ 0) :
    cesaroCurvature a 0 s = a ∧
    cesaroCurvature a 1 s = a * s ∧
    cesaroCurvature a (-1) s * s = a := by
  unfold cesaroCurvature
  refine ⟨by simp, by simp, ?_⟩
  rw [zpow_neg_one]
  field_simp [hs]

-- ============================================================================
-- Theorem Set IV: Erlangen–Lie One-Parameter Symmetry Orbit Framework
-- ============================================================================

/-- An Erlangen–Lie 1-parameter symmetry action of `(ℝ, +)` on a geometric space `X`. -/
structure ErlangenOneParamAction (X : Type*) where
  act : ℝ → X → X
  act_zero : ∀ x : X, act 0 x = x
  act_add : ∀ t s : ℝ, ∀ x : X, act (t + s) x = act t (act s x)

def ErlangenOneParamAction.orbit {X : Type*} (Φ : ErlangenOneParamAction X) (x₀ : X) (t : ℝ) : X :=
  Φ.act t x₀

theorem ErlangenOneParamAction.orbit_evolution {X : Type*}
    (Φ : ErlangenOneParamAction X) (x₀ : X) (t s : ℝ) :
    Φ.orbit x₀ (t + s) = Φ.act t (Φ.orbit x₀ s) :=
  Φ.act_add t s x₀

/-- Concrete 2D similarity action `Sim(2)` generating the Logarithmic Spiral in `ℂ`. -/
def complexSim2Flow (α ω : ℝ) : ErlangenOneParamAction ℂ where
  act t z := Complex.exp (((α : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ)) * z
  act_zero z := by simp
  act_add t s z := by
    push_cast
    have hlin : ((α : ℂ) + (ω : ℂ) * Complex.I) * ((t : ℂ) + (s : ℂ)) =
        ((α : ℂ) + (ω : ℂ) * Complex.I) * (t : ℂ) +
        ((α : ℂ) + (ω : ℂ) * Complex.I) * (s : ℂ) := by ring
    rw [hlin, Complex.exp_add, mul_assoc]

-- ============================================================================
-- Theorem Set V: Emmy Noether's Symmetry–Conservation Theorem (1918)
--   1. SO(2) Rotational Invariance  ⟹  dJ_z/dt = 0
--   2. SE(3) Helical Screw Invariance (φ ↦ φ + ε, z ↦ z + hε)
--      ⟹  Helical Momentum K_h = J_z + h P_z is Conserved!
-- ============================================================================

/-- Axial angular momentum `J_z = m (x v_y - y v_x)`. -/
def angularMomentumZ (m x y vx vy : ℝ) : ℝ := m * (x * vy - y * vx)

/-- Axial linear momentum `P_z = m v_z`. -/
def linearMomentumZ (m vz : ℝ) : ℝ := m * vz

/-- Noether helical momentum `K_h = J_z + h P_z` conjugate to the screw generator `ξ_h = ∂_φ + h ∂_z`. -/
def helicalMomentum (m h x y vx vy vz : ℝ) : ℝ :=
  angularMomentumZ m x y vx vy + h * linearMomentumZ m vz

/-- **Emmy Noether's Rotational Conservation Theorem (`HasDerivAt`)**:
    Along any planar/3D trajectory `(x(t), y(t))` satisfying `x' = v_x`, `y' = v_y` and
    Newton / Euler–Lagrange equations `m v_x' = F_x`, `m v_y' = F_y`, if the force field is
    invariant under `SO(2)` rotations (zero azimuthal generator pairing `x F_y - y F_x = 0`),
    then `J_z(t) = m (x(t) v_y(t) - y(t) v_x(t))` has exact derivative `0`! -/
theorem noether_rotational_angular_momentum_conserved
    (x y vx vy : ℝ → ℝ) (m ax ay Fx Fy t : ℝ)
    (hx : HasDerivAt x (vx t) t)
    (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx ax t)
    (hvy : HasDerivAt vy ay t)
    (hNewtonX : m * ax = Fx)
    (hNewtonY : m * ay = Fy)
    (hRotSymm : x t * Fy - y t * Fx = 0) :
    HasDerivAt (fun s => angularMomentumZ m (x s) (y s) (vx s) (vy s)) 0 t := by
  unfold angularMomentumZ
  have h1 : HasDerivAt (fun s => x s * vy s) (vx t * vy t + x t * ay) t :=
    hx.mul hvy
  have h2 : HasDerivAt (fun s => y s * vx s) (vy t * vx t + y t * ax) t :=
    hy.mul hvx
  have hJz : HasDerivAt (fun s => m * (x s * vy s - y s * vx s))
      (m * ((vx t * vy t + x t * ay) - (vy t * vx t + y t * ax))) t :=
    (h1.sub h2).const_mul m
  convert hJz using 1
  calc
    0 = x t * Fy - y t * Fx := hRotSymm.symm
    _ = x t * (m * ay) - y t * (m * ax) := by rw [← hNewtonX, ← hNewtonY]
    _ = m * ((vx t * vy t + x t * ay) - (vy t * vx t + y t * ax)) := by ring

/-- Corollary: Every Lagrangian central potential `V(x² + y²)` (where `F = -∇V(r²) = (-2x V', -2y V')`)
    automatically satisfies Noether's rotational symmetry and conserves `J_z`. -/
theorem noether_central_potential_conserves_Jz
    (x y vx vy : ℝ → ℝ) (m ax ay dV t : ℝ)
    (hx : HasDerivAt x (vx t) t)
    (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx ax t)
    (hvy : HasDerivAt vy ay t)
    (hELx : m * ax = -(2 * x t * dV))
    (hELy : m * ay = -(2 * y t * dV)) :
    HasDerivAt (fun s => angularMomentumZ m (x s) (y s) (vx s) (vy s)) 0 t := by
  refine noether_rotational_angular_momentum_conserved x y vx vy m ax ay
    (-(2 * x t * dV)) (-(2 * y t * dV)) t hx hy hvx hvy hELx hELy ?_
  ring

/-- **Emmy Noether's 3D Helical Screw Conservation Theorem (`HasDerivAt`)**:
    When a 3D potential or electromagnetic screw field is invariant under a 1-parameter helical
    displacement `(φ ↦ φ + ε, z ↦ z + hε)`—breaking separate rotational and translational
    symmetries while preserving virtual work along the helical Killing vector `(-y, x, h)`:
        `(x F_y - y F_x) + h F_z = 0` —
    the combined **Helical Momentum** `K_h(t) = J_z(t) + h P_z(t)` has exact derivative `0`! -/
theorem noether_helical_screw_momentum_conserved
    (x y vx vy vz : ℝ → ℝ) (m h ax ay az Fx Fy Fz t : ℝ)
    (hx : HasDerivAt x (vx t) t)
    (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx ax t)
    (hvy : HasDerivAt vy ay t)
    (hvz : HasDerivAt vz az t)
    (hNewtonX : m * ax = Fx)
    (hNewtonY : m * ay = Fy)
    (hNewtonZ : m * az = Fz)
    (hScrewSymm : (x t * Fy - y t * Fx) + h * Fz = 0) :
    HasDerivAt (fun s => helicalMomentum m h (x s) (y s) (vx s) (vy s) (vz s)) 0 t := by
  unfold helicalMomentum angularMomentumZ linearMomentumZ
  have h1 : HasDerivAt (fun s => x s * vy s) (vx t * vy t + x t * ay) t := hx.mul hvy
  have h2 : HasDerivAt (fun s => y s * vx s) (vy t * vx t + y t * ax) t := hy.mul hvx
  have hJz : HasDerivAt (fun s => m * (x s * vy s - y s * vx s))
      (m * ((vx t * vy t + x t * ay) - (vy t * vx t + y t * ax))) t :=
    (h1.sub h2).const_mul m
  have hPz : HasDerivAt (fun s => h * (m * vz s)) (h * (m * az)) t :=
    (hvz.const_mul m).const_mul h
  convert hJz.add hPz using 1
  calc
    0 = (x t * Fy - y t * Fx) + h * Fz := hScrewSymm.symm
    _ = (x t * (m * ay) - y t * (m * ax)) + h * (m * az) := by
          rw [← hNewtonX, ← hNewtonY, ← hNewtonZ]
    _ = m * ((vx t * vy t + x t * ay) - (vy t * vx t + y t * ax)) + h * (m * az) := by ring

/-- Explicit value of Noether's helical momentum along the circular helix
    `γ(t) = (R cos t, R sin t, h t)`: `K_h(t) = m (R² + h²)` for all `t ∈ ℝ`. -/
theorem noether_circularHelix_helical_momentum (m R h t : ℝ) :
    let pos := circularHelix R h t
    let vel := circularHelixVel R h t
    helicalMomentum m h pos.1 pos.2.1 vel.1 vel.2.1 vel.2.2 = m * (R ^ 2 + h ^ 2) := by
  dsimp only
  unfold helicalMomentum angularMomentumZ linearMomentumZ circularHelix circularHelixVel
  calc
    m * (R * Real.cos t * (R * Real.cos t) - R * Real.sin t * -(R * Real.sin t)) + h * (m * h)
      = m * (R ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + h ^ 2) := by ring
    _ = m * (R ^ 2 * 1 + h ^ 2) := by rw [Real.sin_sq_add_cos_sq]
    _ = m * (R ^ 2 + h ^ 2) := by ring

-- ============================================================================
-- Theorem Set VI: Poincaré–Thurston Heisenberg Nil Geometry on ℝ³
--   Twisted Non-Abelian Spiral Group Law & Central Helical Holonomy
-- ============================================================================

/-- Point `(x, y, z)` in William Thurston's 3-dimensional `Nil` (Heisenberg) model geometry. -/
@[ext]
structure NilHeisenberg where
  x : ℝ
  y : ℝ
  z : ℝ

instance : One NilHeisenberg where
  one := ⟨0, 0, 0⟩

instance : Mul NilHeisenberg where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩

instance : Inv NilHeisenberg where
  inv a := ⟨-a.x, -a.y, -a.z + a.x * a.y⟩

@[simp] theorem nil_mul_x (a b : NilHeisenberg) : (a * b).x = a.x + b.x := rfl
@[simp] theorem nil_mul_y (a b : NilHeisenberg) : (a * b).y = a.y + b.y := rfl
@[simp] theorem nil_mul_z (a b : NilHeisenberg) : (a * b).z = a.z + b.z + a.x * b.y := rfl
@[simp] theorem nil_inv_x (a : NilHeisenberg) : (a⁻¹).x = -a.x := rfl
@[simp] theorem nil_inv_y (a : NilHeisenberg) : (a⁻¹).y = -a.y := rfl
@[simp] theorem nil_inv_z (a : NilHeisenberg) : (a⁻¹).z = -a.z + a.x * a.y := rfl
@[simp] theorem nil_one_x : (1 : NilHeisenberg).x = 0 := rfl
@[simp] theorem nil_one_y : (1 : NilHeisenberg).y = 0 := rfl
@[simp] theorem nil_one_z : (1 : NilHeisenberg).z = 0 := rfl

/-- `NilHeisenberg` forms a non-abelian 3D Lie group (`Group NilHeisenberg`). -/
instance : Group NilHeisenberg where
  mul_assoc a b c := by
    ext <;> simp <;> ring
  one_mul a := by
    ext <;> simp
  mul_one a := by
    ext <;> simp
  mul_left_inv a := by
    ext <;> simp <;> ring

def nilX (u : ℝ) : NilHeisenberg := ⟨u, 0, 0⟩
def nilY (v : ℝ) : NilHeisenberg := ⟨0, v, 0⟩
def nilZ (w : ℝ) : NilHeisenberg := ⟨0, 0, w⟩

/-- **Central Helical Holonomy in Thurston's `Nil` Geometry**:
    Traversing a horizontal loop `X(u) · Y(v) · X(u)⁻¹ · Y(v)⁻¹` shifts vertically along the
    central helical fiber by `[X(u), Y(v)] = Z(u · v)`! -/
theorem nilHeisenberg_commutator_pitch (u v : ℝ) :
    nilX u * nilY v * (nilX u)⁻¹ * (nilY v)⁻¹ = nilZ (u * v) := by
  ext <;> simp [nilX, nilY, nilZ] <;> ring

theorem nilHeisenberg_non_abelian :
    nilX 1 * nilY 1 ≠ nilY 1 * nilX 1 := by
  intro h
  have hz := congrArg NilHeisenberg.z h
  simp [nilX, nilY] at hz

end MathSpirals.Vol6Unification
