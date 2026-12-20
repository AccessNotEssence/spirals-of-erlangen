/-
  Volume VIII: Arithmetic, Non-Archimedean & Metamathematical Horizons (Batch 1: Exhibits 31 - 33)
  in Lean 4.8 + Mathlib.

  * #31 : Felix Klein (1895) & Caroline Series (1985) — Continued Fractions in `GL(2, ℤ)`,
          Unimodular Determinant `|p_n q_{n-1} - p_{n-1} q_n| = 1`, and Two-Sided Klein Sail Alternation
  * #32 : Gabriel Lamé (1818 & 1844) — Worst-Case Fibonacci Bound `a ≥ F_{n+2}, b ≥ F_{n+1}`
          for Euclidean Division & the `L^p` Superellipse `|x/a|^p + |y/b|^p = 1`
  * #33 : Kurt Hensel (1897), Leopold Vietoris (1927) & David van Dantzig (1930) —
          `p`-adic Strong Ultrametric Inequality & Universal Isosceles Triangle Theorem on `ℚ_[p]`
-/
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

namespace MathSpirals.Vol8ArithmeticHorizons

open Real Filter Topology

-- ============================================================================
-- 31. Klein Sails & Caroline Series — Continued Fractions as GL(2, ℤ) & Hyperbolic Spirals
--     (Felix Klein 1895, Caroline Series 1985)
-- ============================================================================

/-- Elementary continued-fraction step matrix `M(a) = [[a, 1], [1, 0]]` over `ℤ`. -/
def cfStepMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a, 1; 1, 0]

/-- Explicit integer inverse `M(a)⁻¹ = [[0, 1], [1, -a]]` over `ℤ`. -/
def cfStepInvMatrix (a : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; 1, -a]

theorem cfStepMatrix_det (a : ℤ) : (cfStepMatrix a).det = -1 := by
  simp [cfStepMatrix, Matrix.det_fin_two]

/-- Every continued-fraction step matrix `M(a)` belongs to `GL(2, ℤ)`. -/
def cfStepGL (a : ℤ) : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := cfStepMatrix a
  inv := cfStepInvMatrix a
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cfStepMatrix, cfStepInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cfStepMatrix, cfStepInvMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cumulative convergent frame `C_n = M(a_0) M(a_1) ⋯ M(a_{n-1}) ∈ GL(2, ℤ)`. -/
def cfConvergentGL (a : ℕ → ℤ) : ℕ → Matrix.GeneralLinearGroup (Fin 2) ℤ
  | 0 => 1
  | n + 1 => cfConvergentGL a n * cfStepGL (a n)

/-- Classical convergent numerator/denominator pairs `(p_n, p_{n-1})` and `(q_n, q_{n-1})`
    initialized at `(p_{-1}, p_{-2}) = (1, 0)` and `(q_{-1}, q_{-2}) = (0, 1)`. -/
def cfFramePair (a : ℕ → ℤ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | n + 1 =>
      let prev := cfFramePair a n
      ((a n * prev.1.1 + prev.1.2, prev.1.1),
       (a n * prev.2.1 + prev.2.2, prev.2.1))

def cfNum (a : ℕ → ℤ) (n : ℕ) : ℤ := (cfFramePair a (n + 1)).1.1
def cfDen (a : ℕ → ℤ) (n : ℕ) : ℤ := (cfFramePair a (n + 1)).2.1
def cfNumPrev (a : ℕ → ℤ) (n : ℕ) : ℤ := (cfFramePair a (n + 1)).1.2
def cfDenPrev (a : ℕ → ℤ) (n : ℕ) : ℤ := (cfFramePair a (n + 1)).2.2

/-- The `GL(2, ℤ)` matrix `cfConvergentGL a m` coincides entrywise with the classical
    convergent recurrence `[[p_{m-1}, p_{m-2}], [q_{m-1}, q_{m-2}]]`. -/
theorem cfConvergentGL_eq_frame (a : ℕ → ℤ) (m : ℕ) :
    ((cfConvergentGL a m : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(cfFramePair a m).1.1, (cfFramePair a m).1.2;
         (cfFramePair a m).2.1, (cfFramePair a m).2.2] := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  | succ k ih =>
    change ((cfConvergentGL a k : Matrix (Fin 2) (Fin 2) ℤ) * cfStepMatrix (a k)) = _
    rw [ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cfFramePair, cfStepMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Unimodular Determinant Identity in `GL(2, ℤ)`**:
    `p_n q_{n-1} - p_{n-1} q_n = (-1)^(n + 1)` and `|p_n q_{n-1} - p_{n-1} q_n| = 1`. -/
theorem cfFramePair_det (a : ℕ → ℤ) (m : ℕ) :
    (cfFramePair a m).1.1 * (cfFramePair a m).2.2 -
      (cfFramePair a m).1.2 * (cfFramePair a m).2.1 = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp [cfFramePair]
  | succ k ih =>
    simp only [cfFramePair]
    calc
      (a k * (cfFramePair a k).1.1 + (cfFramePair a k).1.2) * (cfFramePair a k).2.1 -
          (cfFramePair a k).1.1 * (a k * (cfFramePair a k).2.1 + (cfFramePair a k).2.2)
        = -((cfFramePair a k).1.1 * (cfFramePair a k).2.2 -
            (cfFramePair a k).1.2 * (cfFramePair a k).2.1) := by ring
      _ = -((-1 : ℤ) ^ k) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 1) := by rw [pow_succ]; ring

theorem cfConvergent_det_alternating (a : ℕ → ℤ) (n : ℕ) :
    cfNum a n * cfDenPrev a n - cfNumPrev a n * cfDen a n = (-1 : ℤ) ^ (n + 1) :=
  cfFramePair_det a (n + 1)

theorem cfConvergent_unimodular_abs (a : ℕ → ℤ) (n : ℕ) :
    |cfNum a n * cfDenPrev a n - cfNumPrev a n * cfDen a n| = 1 := by
  rw [cfConvergent_det_alternating, abs_neg_one_pow]

/-- **Felix Klein's Two-Sided Sail Alternation Theorem (1895)** via Mathlib `GeneralizedContinuedFraction.of`:
    For any real number `v : ℝ` whose continued fraction has not terminated at step `n`:
    * Even convergents `(2k)` lie strictly **below** `v` (forming **Klein's lower sail**);
    * Odd convergents `(2k + 1)` lie strictly **above** `v` (forming **Klein's upper sail**);
    while the full sequence converges to `v` (`GeneralizedContinuedFraction.of_convergence`). -/
theorem klein_sails_signed_error {v : ℝ} {n : ℕ}
    (hNotTerm : ¬(GeneralizedContinuedFraction.of v).TerminatedAt n) :
    ∃ D : ℝ, 0 < D ∧
      v - (GeneralizedContinuedFraction.of v).convergents n = (-1 : ℝ) ^ n / D := by
  let g := GeneralizedContinuedFraction.of v
  obtain ⟨gp, s_nth_eq⟩ : ∃ gp, g.s.get? n = some gp :=
    Option.ne_none_iff_exists'.1 hNotTerm
  obtain ⟨ifp_succ, succ_stream_eq, _⟩ :=
    GeneralizedContinuedFraction.IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some s_nth_eq
  obtain ⟨ifp_n, stream_nth_eq, fr_ne_zero, _⟩ :=
    GeneralizedContinuedFraction.IntFractPair.succ_nth_stream_eq_some_iff.1 succ_stream_eq
  have hsub := GeneralizedContinuedFraction.sub_convergents_eq stream_nth_eq
  simp only [fr_ne_zero, if_false] at hsub
  set B := (g.continuantsAux (n + 1)).b
  set pB := (g.continuantsAux n).b
  have hB : 0 < B := by
    have hfib : (Nat.fib (n + 1) : ℝ) ≤ B := by
      have : ¬g.TerminatedAt (n - 1) :=
        mt (GeneralizedContinuedFraction.terminated_stable n.pred_le) hNotTerm
      exact GeneralizedContinuedFraction.fib_le_of_continuantsAux_b (Or.inr this)
    have hpos : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by
      exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos n))
    linarith
  have hpB : 0 ≤ pB := by
    have hfib : (Nat.fib n : ℝ) ≤ pB := by
      have : ¬g.TerminatedAt (n - 2) :=
        mt (GeneralizedContinuedFraction.terminated_stable (n.sub_le 2)) hNotTerm
      exact GeneralizedContinuedFraction.fib_le_of_continuantsAux_b (Or.inr this)
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.fib n)]
  have hfr : 0 < ifp_n.fr⁻¹ := by
    have hnn := GeneralizedContinuedFraction.IntFractPair.nth_stream_fr_nonneg stream_nth_eq
    exact inv_pos.mpr (lt_of_le_of_ne hnn (Ne.symm fr_ne_zero))
  refine ⟨B * (ifp_n.fr⁻¹ * B + pB), by positivity, hsub⟩

theorem klein_sails_even_below_and_odd_above (v : ℝ) (k : ℕ) :
    (¬(GeneralizedContinuedFraction.of v).TerminatedAt (2 * k) →
      (GeneralizedContinuedFraction.of v).convergents (2 * k) < v) ∧
    (¬(GeneralizedContinuedFraction.of v).TerminatedAt (2 * k + 1) →
      v < (GeneralizedContinuedFraction.of v).convergents (2 * k + 1)) ∧
    Tendsto (GeneralizedContinuedFraction.of v).convergents atTop (𝓝 v) := by
  refine ⟨?_, ?_, GeneralizedContinuedFraction.of_convergence v⟩
  · intro hEven
    rcases klein_sails_signed_error hEven with ⟨D, hD, hEq⟩
    have hPow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hPow] at hEq
    have hPos : 0 < (1 : ℝ) / D := div_pos zero_lt_one hD
    linarith
  · intro hOdd
    rcases klein_sails_signed_error hOdd with ⟨D, hD, hEq⟩
    have hPow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hPow] at hEq
    have hNeg : (-1 : ℝ) / D < 0 := div_neg_of_neg_of_pos (by norm_num) hD
    linarith

-- ============================================================================
-- 32. Gabriel Lamé's Theorem (1844) & the L^p Superellipse Spiral (1818)
-- ============================================================================

/-- Number of division steps executed by Euclid's algorithm on `(a, b)`. -/
def euclidSteps : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, b + 1 => 1 + euclidSteps (b + 1) (a % (b + 1))
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.succ_pos b)

@[simp]
theorem euclidSteps_zero (a : ℕ) : euclidSteps a 0 = 0 := by
  unfold euclidSteps
  rfl

theorem euclidSteps_pos_step (a : ℕ) {b : ℕ} (hb : 0 < b) :
    euclidSteps a b = 1 + euclidSteps b (a % b) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  conv_lhs => unfold euclidSteps

/-- **Gabriel Lamé's Euclidean Complexity Lemma (1844)**:
    If Euclid's GCD algorithm on integers `a > b > 0` takes at least `n` division steps,
    then `a ≥ F_{n+2}` and `b ≥ F_{n+1}`, proving that consecutive Fibonacci numbers are
    the universal worst-case inputs for Euclidean division! -/
theorem lame_euclidean_fib_lower_bound :
    ∀ (n a b : ℕ), 0 < b → b < a → n ≤ euclidSteps a b →
      Nat.fib (n + 2) ≤ a ∧ Nat.fib (n + 1) ≤ b
  | 0, a, b, hb, hab, _ => by
    simp only [zero_add, Nat.fib_two, Nat.fib_one]
    exact ⟨by omega, by omega⟩
  | 1, a, b, hb, hab, _ => by
    have h3 : Nat.fib 3 = 2 := rfl
    rw [h3, Nat.fib_two]
    exact ⟨by omega, by omega⟩
  | m + 2, a, b, hb, hab, hSteps => by
    rw [euclidSteps_pos_step a hb] at hSteps
    have hSubSteps : m + 1 ≤ euclidSteps b (a % b) := by omega
    have hRemNeZero : a % b ≠ 0 := by
      intro h0
      rw [h0, euclidSteps_zero] at hSubSteps
      omega
    have hRemPos : 0 < a % b := Nat.pos_of_ne_zero hRemNeZero
    have hRemLt : a % b < b := Nat.mod_lt a hb
    obtain ⟨ih_b, ih_rem⟩ :=
      lame_euclidean_fib_lower_bound (m + 1) b (a % b) hRemPos hRemLt hSubSteps
    refine ⟨?_, ih_b⟩
    have hQuotPos : 1 ≤ a / b := Nat.div_pos hab.le hb
    have hMul : b ≤ b * (a / b) := by
      simpa using Nat.mul_le_mul_left b hQuotPos
    calc
      Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
      _ ≤ a % b + b := Nat.add_le_add ih_rem ih_b
      _ ≤ a % b + b * (a / b) := Nat.add_le_add_left hMul (a % b)
      _ = b * (a / b) + a % b := Nat.add_comm _ _
      _ = a := Nat.div_add_mod a b

/-- Exact-step corollary of **Lamé's Theorem (1844)**: `euclidSteps a b = n ⟹ a ≥ F_{n+2} ∧ b ≥ F_{n+1}`. -/
theorem lame_theorem_exact {a b n : ℕ} (hb : 0 < b) (hab : b < a) (hn : euclidSteps a b = n) :
    Nat.fib (n + 2) ≤ a ∧ Nat.fib (n + 1) ≤ b :=
  lame_euclidean_fib_lower_bound n a b hb hab (le_of_eq hn.symm)

/-- Sharpness of Lamé's Bound: consecutive Fibonacci numbers `(F_{n+2}, F_{n+1})` (`n ≥ 1`)
    require **exactly** `n` Euclidean division steps! -/
theorem lame_fibonacci_worst_case_sharp :
    ∀ n : ℕ, 1 ≤ n → euclidSteps (Nat.fib (n + 2)) (Nat.fib (n + 1)) = n
  | 0, h => by omega
  | 1, _ => by
    have h3 : Nat.fib 3 = 2 := rfl
    have h2 : Nat.fib 2 = 1 := rfl
    rw [h3, h2, euclidSteps_pos_step 2 zero_lt_one]
    simp
  | k + 2, _ => by
    have hk1 : 1 ≤ k + 1 := by omega
    have ih := lame_fibonacci_worst_case_sharp (k + 1) hk1
    have hPos : 0 < Nat.fib (k + 3) := Nat.fib_pos.mpr (by omega)
    have hLt : Nat.fib (k + 2) < Nat.fib (k + 3) :=
      Nat.fib_lt_fib_succ (by omega)
    rw [euclidSteps_pos_step (Nat.fib (k + 4)) hPos]
    have hRec : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
    have hMod : Nat.fib (k + 4) % Nat.fib (k + 3) = Nat.fib (k + 2) := by
      rw [hRec, Nat.add_mod_right, Nat.mod_eq_of_lt hLt]
    rw [hMod, ih]
    omega

/-- Gabriel Lamé's `L^p` Superellipse curve (1818) in the first quadrant / signed polar form:
    `x(θ) = a · sgn(cos θ) · |cos θ|^(2/p)`, `y(θ) = b · sgn(sin θ) · |sin θ|^(2/p)`. -/
def signedPow (u exp : ℝ) : ℝ :=
  if 0 ≤ u then |u| ^ exp else -(|u| ^ exp)

theorem abs_signedPow (u : ℝ) {exp : ℝ} :
    |signedPow u exp| = |u| ^ exp := by
  unfold signedPow
  have hnn : 0 ≤ |u| ^ exp := Real.rpow_nonneg (abs_nonneg u) exp
  split_ifs
  · exact abs_of_nonneg hnn
  · rw [abs_neg, abs_of_nonneg hnn]

def lameSuperellipse (a b p θ : ℝ) : ℝ × ℝ :=
  (a * signedPow (Real.cos θ) (2 / p),
   b * signedPow (Real.sin θ) (2 / p))

/-- **Lamé's Superellipse Identity (1818)**:
    For every semi-axis pair `a > 0, b > 0`, exponent `p > 0`, and angle `θ ∈ ℝ`,
    `(x, y) = lameSuperellipse a b p θ` satisfies `|x / a|^p + |y / b|^p = 1`. -/
theorem lameSuperellipse_on_Lp_shell {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (θ : ℝ) :
    let pt := lameSuperellipse a b p θ
    |pt.1 / a| ^ p + |pt.2 / b| ^ p = 1 := by
  dsimp only
  unfold lameSuperellipse
  rw [mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']
  rw [abs_signedPow, abs_signedPow]
  rw [← Real.rpow_mul (abs_nonneg (Real.cos θ)), ← Real.rpow_mul (abs_nonneg (Real.sin θ))]
  have hCancel : (2 / p) * p = (2 : ℝ) := div_mul_cancel₀ 2 hp.ne'
  rw [hCancel, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs]
  rw [add_comm]
  exact Real.sin_sq_add_cos_sq θ

-- ============================================================================
-- 33. The p-adic Solenoid & Non-Archimedean Ultrametric Spiral
--     (Kurt Hensel 1897, Leopold Vietoris 1927, David van Dantzig 1930)
-- ============================================================================

/-- **Strong Ultrametric Triangle Inequality** on Hensel's `p`-adic field `ℚ_[p]`:
    `|x + y|_p ≤ max(|x|_p, |y|_p)` and `dist(x, z) ≤ max(dist(x, y), dist(y, z))`. -/
theorem padic_strong_ultrametric_inequality (p : ℕ) [Fact p.Prime] (x y z : ℚ_[p]) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ ∧ dist x z ≤ max (dist x y) (dist y z) := by
  refine ⟨padicNormE.nonarchimedean x y, ?_⟩
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hDecomp : x - z = (x - y) + (y - z) := by ring
  rw [hDecomp]
  exact padicNormE.nonarchimedean (x - y) (y - z)

/-- **Universal Non-Archimedean Isosceles Triangle Theorem**:
    Every triangle `(x, y, z)` in `ℚ_[p]` is isosceles, with its third side never exceeding
    the length of the two equal legs! -/
theorem padic_every_triangle_is_isosceles (p : ℕ) [Fact p.Prime] (x y z : ℚ_[p]) :
    (dist x y = dist y z ∧ dist x z ≤ dist x y) ∨
    (dist x z = dist y z ∧ dist x y ≤ dist y z) ∨
    (dist x z = dist x y ∧ dist y z ≤ dist x y) := by
  rcases lt_trichotomy (dist x y) (dist y z) with hlt | heq | hgt
  · refine Or.inr (Or.inl ⟨?_, hlt.le⟩)
    simp only [dist_eq_norm] at hlt ⊢
    have hDecomp : x - z = (x - y) + (y - z) := by ring
    rw [hDecomp, padicNormE.add_eq_max_of_ne hlt.ne]
    exact max_eq_right hlt.le
  · refine Or.inl ⟨heq, ?_⟩
    have hUltra := (padic_strong_ultrametric_inequality p x y z).2
    rwa [← heq, max_self] at hUltra
  · refine Or.inr (Or.inr ⟨?_, hgt.le⟩)
    simp only [dist_eq_norm] at hgt ⊢
    have hDecomp : x - z = (x - y) + (y - z) := by ring
    rw [hDecomp, padicNormE.add_eq_max_of_ne hgt.ne']
    exact max_eq_left hgt.le

/-- **Hensel–Solenoid Geometric Contraction Law**:
    Powers `p^n` wrap deeper into the `p`-adic solenoid fibers `p^n ℤ_p` while their
    non-Archimedean norm `|p^n|_p = p^(-n)` spirals geometrically to `0` as `n → ∞`. -/
theorem padic_solenoid_fiber_contraction (p : ℕ) [hp : Fact p.Prime] :
    (∀ n : ℕ, ‖(p : ℚ_[p]) ^ n‖ = ((p : ℝ)⁻¹) ^ n) ∧
    Tendsto (fun n : ℕ => ‖(p : ℚ_[p]) ^ n‖) atTop (𝓝 0) := by
  have hStep : ∀ n : ℕ, ‖(p : ℚ_[p]) ^ n‖ = ((p : ℝ)⁻¹) ^ n := by
    intro n
    rw [padicNormE.norm_p_pow, zpow_neg, zpow_natCast, inv_pow]
  refine ⟨hStep, ?_⟩
  simp_rw [hStep]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.one_lt
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one hp1)

end MathSpirals.Vol8ArithmeticHorizons
