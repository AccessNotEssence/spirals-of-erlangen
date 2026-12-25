/-
  Volume VIII: Arithmetic, Non-Archimedean & Metamathematical Horizons (Batch 2: Exhibits 34 - 36)
  in Lean 4.8 + Mathlib.

  * #34 : Édouard Lucas (1878) & Wacław Sierpiński (1915) — Pascal's Triangle mod 2,
          Carry-Free Binary Structure `(a + b).choose a % 2 = 1 ↔ a &&& b = 0`,
          Gasket Cell Count `3^m`, and Sierpiński Self-Similarity Scaling `2^(log 3 / log 2) = 3`
  * #35 : Mikhail Suslin (1920), Ronald Jensen (1968), Robert Solovay & Stanley Tennenbaum (1971) —
          Countable Chain Condition (`OrderCCC`), Order Separability (`OrderSeparable`),
          the Suslin Hypothesis as a pure `Prop` (ZFC independence horizon), and `Separable → CCC`
  * #36 : Georg Cantor (1878), Kurt Gödel (1931), F. William Lawvere (1969) & Douglas Hofstadter (1979) —
          Cantor's Diagonal Pairing Bijection `ℕ × ℕ ≃ ℕ`, Lossless Gödel Syntax-Tree Coding,
          and Lawvere's Categorical Fixed-Point Theorem unifying Cantor & Gödel Diagonalization
-/
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Antichain
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

namespace MathSpirals.Vol8Metamathematics

open Polynomial Finset

-- ============================================================================
-- 34. Sierpiński Arrowhead Curve & Pascal's Triangle mod 2
--     (Édouard Lucas 1878, Wacław Sierpiński 1915)
-- ============================================================================

/-- Freshman's Dream `(X + 1)^2 = X^2 + 1 = expand 2 (X + 1)` over `GF(2) = ZMod 2`. -/
lemma X_add_one_sq_zmod2 :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ 2 =
      Polynomial.expand (ZMod 2) 2 (Polynomial.X + 1) := by
  have h11 : (1 + 1 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_one Polynomial.C, ← map_add]
    have hz : (1 + 1 : ZMod 2) = 0 := by decide
    rw [hz, map_zero]
  calc
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ 2
      = Polynomial.X ^ 2 + (1 + 1) * Polynomial.X + 1 := by ring
    _ = Polynomial.X ^ 2 + 0 * Polynomial.X + 1 := by rw [h11]
    _ = Polynomial.expand (ZMod 2) 2 Polynomial.X +
          Polynomial.expand (ZMod 2) 2 1 := by simp
    _ = Polynomial.expand (ZMod 2) 2 (Polynomial.X + 1) :=
          (AlgHom.map_add _ _ _).symm

lemma X_add_one_two_mul_pow_zmod2 (q : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 * q) =
      Polynomial.expand (ZMod 2) 2 ((Polynomial.X + 1) ^ q) := by
  rw [pow_mul, X_add_one_sq_zmod2, ← AlgHom.map_pow]

lemma choose_two_mul_even_mod_two (q r : ℕ) :
    (2 * q).choose (2 * r) % 2 = q.choose r % 2 := by
  have hpoly : (((2 * q).choose (2 * r) : ℕ) : ZMod 2) = ((q.choose r : ℕ) : ZMod 2) := by
    rw [← Polynomial.coeff_X_add_one_pow (R := ZMod 2) (2 * q) (2 * r),
        X_add_one_two_mul_pow_zmod2,
        Polynomial.coeff_expand (by decide : 0 < 2),
        if_pos ⟨r, rfl⟩,
        Nat.mul_div_right r (by decide : 0 < 2),
        Polynomial.coeff_X_add_one_pow]
  have hval := congrArg ZMod.val hpoly
  simpa only [ZMod.val_natCast] using hval

lemma choose_two_mul_odd_mod_two (q r : ℕ) :
    (2 * q).choose (2 * r + 1) % 2 = 0 := by
  have hndvd : ¬ (2 ∣ 2 * r + 1) := by omega
  have hpoly : (((2 * q).choose (2 * r + 1) : ℕ) : ZMod 2) = 0 := by
    rw [← Polynomial.coeff_X_add_one_pow (R := ZMod 2) (2 * q) (2 * r + 1),
        X_add_one_two_mul_pow_zmod2,
        Polynomial.coeff_expand (by decide : 0 < 2),
        if_neg hndvd]
  have hval := congrArg ZMod.val hpoly
  simpa only [ZMod.val_natCast, ZMod.val_zero] using hval

lemma choose_two_mul_add_one_even_mod_two (q r : ℕ) :
    (2 * q + 1).choose (2 * r) % 2 = q.choose r % 2 := by
  cases r with
  | zero => simp
  | succ r' =>
    have hstep : (2 * q + 1).choose (2 * (r' + 1)) =
        (2 * q).choose (2 * r' + 1) + (2 * q).choose (2 * (r' + 1)) := by
      simpa [Nat.mul_succ] using Nat.choose_succ_succ (2 * q) (2 * r' + 1)
    rw [hstep, Nat.add_mod, choose_two_mul_odd_mod_two, choose_two_mul_even_mod_two]
    simp

lemma choose_two_mul_add_one_odd_mod_two (q r : ℕ) :
    (2 * q + 1).choose (2 * r + 1) % 2 = q.choose r % 2 := by
  rw [Nat.choose_succ_succ (2 * q) (2 * r), Nat.add_mod,
      choose_two_mul_even_mod_two, choose_two_mul_odd_mod_two]
  simp

/-- **Lucas's Theorem mod 2 (Single Binary Step, Édouard Lucas 1878)**:
    The parity of `\binom{n}{k}` factors into the least-significant bit binomial coefficient
    `\binom{n \bmod 2}{k \bmod 2}` times the shifted quotient `\binom{\lfloor n/2 \rfloor}{\lfloor k/2 \rfloor}` mod 2. -/
theorem lucas_mod_two_step (n k : ℕ) :
    n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 := by
  have hn : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hk : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1 <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · conv_lhs => rw [← hn, ← hk, hn0, hk0, Nat.add_zero, Nat.add_zero]
    rw [hn0, hk0, choose_two_mul_even_mod_two]
    simp
  · conv_lhs => rw [← hn, ← hk, hn0, hk1, Nat.add_zero]
    rw [hn0, hk1, choose_two_mul_odd_mod_two]
    simp
  · conv_lhs => rw [← hn, ← hk, hn1, hk0]
    simp only [Nat.add_zero, hn1, hk0, choose_two_mul_add_one_even_mod_two, Nat.choose_zero_right, one_mul, Nat.mod_mod]
  · conv_lhs => rw [← hn, ← hk, hn1, hk1]
    rw [hn1, hk1, choose_two_mul_add_one_odd_mod_two]
    simp

/-- **Lucas–Kummer Carry-Free Binary Theorem mod 2**:
    `\binom{a + b}{a} ≡ 1 (mod 2)` if and only if adding `a` and `b` in base 2 produces
    **zero binary carries** (`a &&& b = 0`), bridging discrete 2-adic valuation (`#33`) with
    Pascal's Sierpiński gasket (`#34`). -/
theorem lucas_kummer_carry_free_mod_two :
    ∀ a b : ℕ, (a + b).choose a % 2 = 1 ↔ a &&& b = 0 := by
  intro a b
  induction' hsum : a + b using Nat.strong_induction_on with s ih generalizing a b
  subst hsum
  by_cases hzero : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    simp
  · rw [lucas_mod_two_step (a + b) a]
    have hbit0 : (a &&& b) % 2 = (if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) := by
      have ht := Nat.testBit_and a b 0
      simp only [Nat.testBit_zero] at ht
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
        rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hab0 | hab1 <;>
        simp_all
    have hdiv_and : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_and]
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have hsum_mod : (a + b) % 2 = 0 := by omega
      have hsum_div : (a + b) / 2 = a / 2 + b / 2 := by omega
      have hlt : a / 2 + b / 2 < a + b := by omega
      rw [hsum_mod, ha0, hsum_div]
      simp only [Nat.choose_self, one_mul, Nat.mod_mod]
      rw [ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl]
      constructor
      · intro hq
        have hm : (a &&& b) % 2 = 0 := by simp [hbit0, ha0]
        omega
      · intro hab
        rw [← hdiv_and, hab]
    · have hsum_mod : (a + b) % 2 = 1 := by omega
      have hsum_div : (a + b) / 2 = a / 2 + b / 2 := by omega
      have hlt : a / 2 + b / 2 < a + b := by omega
      rw [hsum_mod, ha0, hsum_div]
      simp only [Nat.choose_zero_right, one_mul, Nat.mod_mod]
      rw [ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl]
      constructor
      · intro hq
        have hm : (a &&& b) % 2 = 0 := by simp [hbit0, ha0]
        omega
      · intro hab
        rw [← hdiv_and, hab]
    · have hsum_mod : (a + b) % 2 = 1 := by omega
      have hsum_div : (a + b) / 2 = a / 2 + b / 2 := by omega
      have hlt : a / 2 + b / 2 < a + b := by omega
      rw [hsum_mod, ha1, hsum_div]
      simp only [Nat.choose_self, one_mul, Nat.mod_mod]
      rw [ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl]
      constructor
      · intro hq
        have hm : (a &&& b) % 2 = 0 := by simp [hbit0, hb0]
        omega
      · intro hab
        rw [← hdiv_and, hab]
    · have hsum_mod : (a + b) % 2 = 0 := by omega
      rw [hsum_mod, ha1]
      simp only [Nat.choose_zero_succ, zero_mul, Nat.zero_mod, zero_ne_one, false_iff]
      intro hab
      have hm : (a &&& b) % 2 = 1 := by simp [hbit0, ha1, hb1]
      omega

/-- **Bitmask Dominance Form of Lucas's Theorem mod 2**:
    For `k ≤ n`, `\binom{n}{k}` is odd iff every `1`-bit of `k` is a `1`-bit of `n` (`k &&& n = k`). -/
theorem lucas_choose_odd_iff_submask {n k : ℕ} (hkn : k ≤ n) :
    n.choose k % 2 = 1 ↔ k &&& n = k := by
  have hsplit : k + (n - k) = n := Nat.add_sub_of_le hkn
  conv_lhs => rw [← hsplit]
  rw [lucas_kummer_carry_free_mod_two k (n - k)]
  -- With zero binary carries between `k` and `n - k`, bitwise AND `k &&& (k + (n - k))` equals `k`
  -- iff `k &&& (n - k) = 0`.
  have hno_carry_xor :
      ∀ a b : ℕ, a &&& b = 0 ↔ a &&& (a + b) = a := by
    intro a b
    induction' hs : a + b using Nat.strong_induction_on with s ih generalizing a b
    subst hs
    by_cases hz : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
    · have hbit_ab : ∀ x y : ℕ, (x &&& y) % 2 = (if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0) := by
        intro x y
        have ht := Nat.testBit_and x y 0
        simp only [Nat.testBit_zero] at ht
        rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1 <;>
          rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1 <;>
          rcases Nat.mod_two_eq_zero_or_one (x &&& y) with hxy0 | hxy1 <;>
          simp_all
      have hdiv_ab : ∀ x y : ℕ, (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        intro x y
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_and]
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · have hlt : a / 2 + b / 2 < a + b := by omega
        have hsd : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        constructor
        · intro h0
          have hq : (a / 2) &&& (b / 2) = 0 := by rw [← hdiv_ab, h0]
          have hqd : (a &&& (a + b)) / 2 = a / 2 := by rw [hdiv_ab, hsd]; exact hih.mp hq
          have hqm : (a &&& (a + b)) % 2 = 0 := by simp [hbit_ab, ha0]
          omega
        · intro ha_eq
          have hqd : (a / 2) &&& (a / 2 + b / 2) = a / 2 := by
            rw [← hsd, ← hdiv_ab, ha_eq]
          have hq0 := hih.mpr hqd
          have hqm : (a &&& b) % 2 = 0 := by simp [hbit_ab, ha0]
          have hqd0 : (a &&& b) / 2 = 0 := by rw [hdiv_ab, hq0]
          omega
      · have hlt : a / 2 + b / 2 < a + b := by omega
        have hsd : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        constructor
        · intro h0
          have hq : (a / 2) &&& (b / 2) = 0 := by rw [← hdiv_ab, h0]
          have hqd : (a &&& (a + b)) / 2 = a / 2 := by rw [hdiv_ab, hsd]; exact hih.mp hq
          have hqm : (a &&& (a + b)) % 2 = 0 := by simp [hbit_ab, ha0]
          omega
        · intro ha_eq
          have hqd : (a / 2) &&& (a / 2 + b / 2) = a / 2 := by
            rw [← hsd, ← hdiv_ab, ha_eq]
          have hq0 := hih.mpr hqd
          have hqm : (a &&& b) % 2 = 0 := by simp [hbit_ab, ha0]
          have hqd0 : (a &&& b) / 2 = 0 := by rw [hdiv_ab, hq0]
          omega
      · have hlt : a / 2 + b / 2 < a + b := by omega
        have hsd : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hsm : (a + b) % 2 = 1 := by omega
        have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        constructor
        · intro h0
          have hq : (a / 2) &&& (b / 2) = 0 := by rw [← hdiv_ab, h0]
          have hqd : (a &&& (a + b)) / 2 = a / 2 := by rw [hdiv_ab, hsd]; exact hih.mp hq
          have hqm : (a &&& (a + b)) % 2 = 1 := by simp [hbit_ab, ha1, hsm]
          omega
        · intro ha_eq
          have hqd : (a / 2) &&& (a / 2 + b / 2) = a / 2 := by
            rw [← hsd, ← hdiv_ab, ha_eq]
          have hq0 := hih.mpr hqd
          have hqm : (a &&& b) % 2 = 0 := by simp [hbit_ab, hb0]
          have hqd0 : (a &&& b) / 2 = 0 := by rw [hdiv_ab, hq0]
          omega
      · have hsm : (a + b) % 2 = 0 := by omega
        constructor
        · intro h0
          have hqm : (a &&& b) % 2 = 1 := by simp [hbit_ab, ha1, hb1]
          omega
        · intro ha_eq
          have hqm : (a &&& (a + b)) % 2 = 0 := by simp [hbit_ab, hsm]
          omega
  rw [hno_carry_xor k (n - k), hsplit]

/-- **Pascal–Sierpiński Triple Self-Replication Theorem (`3^m` Odd Cells in `2^m` Rows)**:
    In the first `2^m` rows of Pascal's triangle mod 2, each odd cell spawns exactly `3` odd cells
    at the next dyadic scale (`(2q, 2r)`, `(2q+1, 2r)`, `(2q+1, 2r+1)`) and `1` central even void
    (`(2q, 2r+1)`), so the total number of odd binomial coefficients is `3^m`. -/
theorem sierpinski_pascal_odd_count (m : ℕ) :
    (∑ n ∈ Finset.range (2 ^ m), ∑ k ∈ Finset.range (2 ^ m), n.choose k % 2) = 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit_range : ∀ (N : ℕ) (f : ℕ → ℕ),
        (∑ x ∈ Finset.range (2 * N), f x) =
          (∑ q ∈ Finset.range N, (f (2 * q) + f (2 * q + 1))) := by
      intro N f
      induction N with
      | zero => simp
      | succ t iht =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, iht, Finset.sum_range_succ]
        ring
    rw [pow_succ' 2 m, hsplit_range (2 ^ m)]
    have hinner : ∀ q ∈ Finset.range (2 ^ m),
        (∑ k ∈ Finset.range (2 * 2 ^ m), (2 * q).choose k % 2) +
          (∑ k ∈ Finset.range (2 * 2 ^ m), (2 * q + 1).choose k % 2) =
        3 * (∑ r ∈ Finset.range (2 ^ m), q.choose r % 2) := by
      intro q _
      rw [hsplit_range (2 ^ m) (fun k => (2 * q).choose k % 2),
          hsplit_range (2 ^ m) (fun k => (2 * q + 1).choose k % 2),
          ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [choose_two_mul_even_mod_two, choose_two_mul_odd_mod_two,
          choose_two_mul_add_one_even_mod_two, choose_two_mul_add_one_odd_mod_two]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih, pow_succ' 3 m]

/-- **Sierpiński Self-Similarity & Hausdorff Dimension Scaling Law (1915)**:
    Doubling the linear resolution (`scale = 2`) triples the active sub-simplices / arrowhead segments
    (`3 = 2^(d_H)` with Hausdorff dimension `d_H = log 3 / log 2`). -/
def sierpinskiHausdorffDim : ℝ :=
  Real.log 3 / Real.log 2

theorem sierpinski_hausdorff_scaling :
    (2 : ℝ) ^ sierpinskiHausdorffDim = 3 := by
  unfold sierpinskiHausdorffDim
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hlog2_ne : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h2pos (by norm_num)
  rw [Real.rpow_def_of_pos h2pos, mul_div_cancel₀ _ hlog2_ne, Real.exp_log h3pos]

theorem sierpinski_dyadic_generation_scaling (m : ℕ) :
    ((2 : ℝ) ^ m) ^ sierpinskiHausdorffDim = (3 : ℝ) ^ m := by
  rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (m : ℝ) sierpinskiHausdorffDim,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      sierpinski_hausdorff_scaling, Real.rpow_natCast]

-- ============================================================================
-- 35. Suslin Tree & the Countable Chain Condition (ccc) Horizon
--     (Mikhail Suslin 1920, Ronald Jensen 1968, Solovay & Tennenbaum 1971)
-- ============================================================================

/-- An open interval `(I.1, I.2)` in a preorder `L` is nonempty if `∃ x, I.1 < x ∧ x < I.2`. -/
def NonemptyOpenInterval (L : Type*) [Preorder L] (I : L × L) : Prop :=
  ∃ x : L, I.1 < x ∧ x < I.2

/-- **Countable Chain Condition (`OrderCCC` / Cellularity)** on a linear order `L`:
    Every pairwise-disjoint family of nonempty open intervals `(a, b) ⊆ L` is countable. -/
def OrderCCC (L : Type*) [LinearOrder L] : Prop :=
  ∀ 𝒜 : Set (L × L),
    (∀ I ∈ 𝒜, NonemptyOpenInterval L I) →
    𝒜.PairwiseDisjoint (fun I => Set.Ioo I.1 I.2) →
    𝒜.Countable

/-- **Order Separability (`OrderSeparable`)**:
    `L` admits a countable order-dense subset `D ⊆ L` meeting every nonempty open interval. -/
def OrderSeparable (L : Type*) [Preorder L] : Prop :=
  ∃ D : Set L, D.Countable ∧
    ∀ a b : L, (∃ x : L, a < x ∧ x < b) → ∃ d ∈ D, a < d ∧ d < b

/-- **Forcing / Tree Strong Incompatibility Antichain & Poset `CCC`**:
    In a preorder `(T, ≤)`, `A ⊆ T` is a strong antichain if distinct elements have no common upper bound. -/
def IsStrongAntichain {T : Type*} [Preorder T] (A : Set T) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → x ≠ y → ¬ ∃ z : T, x ≤ z ∧ y ≤ z

def PosetCCC (T : Type*) [Preorder T] : Prop :=
  ∀ A : Set T, IsStrongAntichain A → A.Countable

/-- **Suslin Tree Predicate (`IsSuslinTree`, pure `Prop` — NEVER asserted as an axiom)**:
    An uncountable partial order `(T, ≤)` in which every chain (branch) is countable and
    every antichain (horizontal slice) is countable. -/
def IsSuslinTree (T : Type*) [PartialOrder T] : Prop :=
  ¬ (Set.univ : Set T).Countable ∧
  (∀ C : Set T, IsChain (· ≤ ·) C → C.Countable) ∧
  (∀ A : Set T, IsAntichain (· ≤ ·) A → A.Countable)

/-- **Mikhail Suslin's Hypothesis (1920, *Problème 3*, formulated strictly as a pure `Prop`)**:
    Asks whether the converse `OrderCCC L → OrderSeparable L` holds for every unbounded dense
    linear order `L`. Independent of ZFC: false in Gödel's `L` (`♢`, Jensen 1968), consistent
    with ZFC via iterated forcing / `MA + ¬CH` (Solovay & Tennenbaum 1971). -/
def SuslinHypothesisFor (L : Type*) [LinearOrder L] : Prop :=
  NoMinOrder L → NoMaxOrder L → DenselyOrdered L → OrderCCC L → OrderSeparable L

def SuslinTreeFree (T : Type*) [PartialOrder T] : Prop :=
  ¬ IsSuslinTree T

/-- **Classical ZFC Direction (`OrderSeparable → OrderCCC`)**:
    Every order-separable linear order satisfies the Countable Chain Condition (`OrderCCC`).
    Proved completely from standard ZFC choice axioms by injecting any disjoint family of
    nonempty open intervals into the countable dense subset `D`. -/
theorem orderSeparable_implies_orderCCC {L : Type*} [LinearOrder L]
    (hsep : OrderSeparable L) : OrderCCC L := by
  rcases hsep with ⟨D, hD_count, hD_dense⟩
  intro 𝒜 hne hdisj
  haveI : Countable D := hD_count.to_subtype
  have hchoice : ∀ I : 𝒜, ∃ d : D, (d : L) ∈ Set.Ioo I.1.1 I.1.2 := by
    intro I
    rcases hD_dense I.1.1 I.1.2 (hne I.1 I.2) with ⟨d, hdD, hal, hlb⟩
    exact ⟨⟨d, hdD⟩, ⟨hal, hlb⟩⟩
  choose φ hφ using hchoice
  have hφ_inj : Function.Injective φ := by
    intro I J hIJ
    by_contra hneIJ
    have hne_val : (I : L × L) ≠ (J : L × L) := fun h => hneIJ (Subtype.ext h)
    have hdisjIJ : Disjoint (Set.Ioo I.1.1 I.1.2) (Set.Ioo J.1.1 J.1.2) :=
      hdisj I.2 J.2 hne_val
    have hmemI : ((φ I : D) : L) ∈ Set.Ioo I.1.1 I.1.2 := hφ I
    have hmemJ : ((φ I : D) : L) ∈ Set.Ioo J.1.1 J.1.2 := by
      rw [hIJ]
      exact hφ J
    exact Set.disjoint_left.mp hdisjIJ hmemI hmemJ
  haveI : Countable 𝒜 := Function.Injective.countable hφ_inj
  exact Set.to_countable 𝒜

/-- **Poset / Forcing Cofinal-Separability Implies `PosetCCC`**:
    If a preorder `T` admits a countable cofinal/dense subset `D` (`∀ x, ∃ d ∈ D, x ≤ d`),
    then every strong incompatibility antichain in `T` is countable. -/
theorem countableCofinal_implies_posetCCC {T : Type*} [Preorder T]
    (hsep : ∃ D : Set T, D.Countable ∧ ∀ x : T, ∃ d ∈ D, x ≤ d) : PosetCCC T := by
  rcases hsep with ⟨D, hD_count, hD_cof⟩
  intro A hanti
  haveI : Countable D := hD_count.to_subtype
  have hpick : ∀ x : A, ∃ d : D, (x : T) ≤ (d : T) := by
    intro x
    rcases hD_cof x.1 with ⟨d, hdD, hxd⟩
    exact ⟨⟨d, hdD⟩, hxd⟩
  choose ψ hψ using hpick
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    by_contra hne
    have hne_val : (x : T) ≠ (y : T) := fun h => hne (Subtype.ext h)
    have hub : ∃ z : T, (x : T) ≤ z ∧ (y : T) ≤ z := by
      refine ⟨(ψ x : T), hψ x, ?_⟩
      rw [hxy]
      exact hψ y
    exact hanti x.2 y.2 hne_val hub
  haveI : Countable A := Function.Injective.countable hψ_inj
  exact Set.to_countable A

/-- **Cantor's Continuum `ℝ` Witness**:
    Via the countable dense rationals `ℚ ↪ ℝ`, the real line satisfies both `OrderSeparable ℝ`
    and `OrderCCC ℝ` (and hence `SuslinHypothesisFor ℝ`). -/
theorem real_orderSeparable : OrderSeparable ℝ := by
  refine ⟨Set.range (Rat.cast : ℚ → ℝ), Set.countable_range _, ?_⟩
  intro a b ⟨x, hax, hxb⟩
  rcases exists_rat_btwn (lt_trans hax hxb) with ⟨q, haq, hqb⟩
  exact ⟨(q : ℝ), ⟨q, rfl⟩, haq, hqb⟩

theorem real_orderCCC : OrderCCC ℝ :=
  orderSeparable_implies_orderCCC real_orderSeparable

-- ============================================================================
-- 36. Gödel Numbering, Cantor Pairing & the Lawvere Strange Loop
--     (Georg Cantor 1878, Kurt Gödel 1931, F. William Lawvere 1969, D. Hofstadter 1979)
-- ============================================================================

/-- Triangular numbers `tri m = 0 + 1 + ⋯ + m = m (m + 1) / 2`. -/
def cantorTri : ℕ → ℕ
  | 0 => 0
  | m + 1 => (m + 1) + cantorTri m

theorem two_mul_cantorTri (m : ℕ) : 2 * cantorTri m = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [cantorTri]
    linarith

/-- **Georg Cantor's Diagonal Pairing Polynomial (1878)**:
    `π(x, y) = y + tri(x + y) = (x + y)(x + y + 1)/2 + y`. -/
def cantorPair (p : ℕ × ℕ) : ℕ :=
  p.2 + cantorTri (p.1 + p.2)

theorem two_mul_cantorPair (x y : ℕ) :
    2 * cantorPair (x, y) = (x + y) * (x + y + 1) + 2 * y := by
  unfold cantorPair
  linarith [two_mul_cantorTri (x + y)]

/-- Single step along Cantor's first-quadrant diagonal spiral `ℕ × ℕ`:
    `(0, y) ↦ (y + 1, 0)` (jump to next diagonal) and `(x + 1, y) ↦ (x, y + 1)` (slide up-left). -/
def cantorStep : ℕ × ℕ → ℕ × ℕ
  | (0, y) => (y + 1, 0)
  | (x + 1, y) => (x, y + 1)

/-- Constructive structural inverse `cantorUnpair : ℕ → ℕ × ℕ` tracing Cantor's spiral step by step. -/
def cantorUnpair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => cantorStep (cantorUnpair n)

theorem cantorPair_step (p : ℕ × ℕ) :
    cantorPair (cantorStep p) = cantorPair p + 1 := by
  rcases p with ⟨_ | x, y⟩
  · simp [cantorStep, cantorPair, cantorTri]
    omega
  · simp only [cantorStep, cantorPair]
    have hsum : x + (y + 1) = (x + 1) + y := by omega
    rw [hsum]
    omega

/-- **Right Inverse of Cantor Pairing**: `cantorPair (cantorUnpair n) = n` for all `n : ℕ`. -/
theorem cantorPair_unpair (n : ℕ) : cantorPair (cantorUnpair n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [cantorUnpair, cantorPair_step, ih]

private lemma cantorUnpair_slide :
    ∀ (k n x y : ℕ), cantorUnpair n = (k + x, y) → cantorUnpair (k + n) = (x, k + y)
  | 0, n, x, y, h => by simpa using h
  | k + 1, n, x, y, h => by
    have hstep : cantorUnpair (n + 1) = (k + x, y + 1) := by
      rw [cantorUnpair, h]
      have : k + 1 + x = (k + x) + 1 := by omega
      rw [this, cantorStep]
    have hrec := cantorUnpair_slide k (n + 1) x (y + 1) hstep
    have h1 : k + (n + 1) = k + 1 + n := by omega
    have h2 : k + (y + 1) = k + 1 + y := by omega
    rwa [h1, h2] at hrec

private lemma cantorUnpair_tri (s : ℕ) : cantorUnpair (cantorTri s) = (s, 0) := by
  induction s with
  | zero => rfl
  | succ s' ih =>
    have hsl : cantorUnpair (s' + cantorTri s') = (0, s') := by
      have h0 : cantorUnpair (cantorTri s') = (s' + 0, 0) := by simpa using ih
      simpa using cantorUnpair_slide s' (cantorTri s') 0 0 h0
    have htri : cantorTri (s' + 1) = (s' + cantorTri s') + 1 := by
      simp [cantorTri]; omega
    rw [htri, cantorUnpair, hsl, cantorStep]

/-- **Left Inverse of Cantor Pairing**: `cantorUnpair (cantorPair p) = p` for all `p : ℕ × ℕ`. -/
theorem cantorUnpair_pair (p : ℕ × ℕ) : cantorUnpair (cantorPair p) = p := by
  rcases p with ⟨x, y⟩
  have h0 : cantorUnpair (cantorTri (x + y)) = (y + x, 0) := by
    rw [cantorUnpair_tri, Nat.add_comm]
  have hsl := cantorUnpair_slide y (cantorTri (x + y)) x 0 h0
  simpa [cantorPair] using hsl

/-- **Georg Cantor's 1878 Diagonal Pairing Equivalence `ℕ × ℕ ≃ ℕ`**. -/
def cantorPairEquiv : ℕ × ℕ ≃ ℕ where
  toFun := cantorPair
  invFun := cantorUnpair
  left_inv := cantorUnpair_pair
  right_inv := cantorPair_unpair

/-- **Inductive Syntax Trees & Lossless Gödel Numbering (`Kurt Gödel 1931`)**:
    Encodes arbitrary binary formula trees losslessly into `ℕ` via `cantorPair`. -/
inductive GodelSyntaxTree : Type
  | atom : ℕ → GodelSyntaxTree
  | node : GodelSyntaxTree → GodelSyntaxTree → GodelSyntaxTree
  deriving DecidableEq, Repr

def godelEncode : GodelSyntaxTree → ℕ
  | .atom k => cantorPair (0, k)
  | .node l r => cantorPair (1, cantorPair (godelEncode l, godelEncode r))

/-- Every syntax tree is uniquely determined by its Gödel number (`Injective godelEncode`). -/
theorem godelEncode_injective : Function.Injective godelEncode := by
  intro t₁
  induction t₁ with
  | atom k₁ =>
    intro t₂ heq
    cases t₂ with
    | atom k₂ =>
      have hp := congrArg cantorUnpair heq
      simp only [godelEncode, cantorUnpair_pair, Prod.mk.injEq] at hp
      exact congrArg GodelSyntaxTree.atom hp.2
    | node l₂ r₂ =>
      have hp := congrArg cantorUnpair heq
      simp only [godelEncode, cantorUnpair_pair, Prod.mk.injEq] at hp
      exact False.elim hp.1
  | node l₁ r₁ ihl ihr =>
    intro t₂ heq
    cases t₂ with
    | atom k₂ =>
      have hp := congrArg cantorUnpair heq
      simp only [godelEncode, cantorUnpair_pair, Prod.mk.injEq] at hp
      exact False.elim hp.1
    | node l₂ r₂ =>
      have hp := congrArg cantorUnpair heq
      simp only [godelEncode, cantorUnpair_pair, Prod.mk.injEq] at hp
      have hsub := congrArg cantorUnpair hp.2
      simp only [cantorUnpair_pair, Prod.mk.injEq] at hsub
      rw [ihl hsub.1, ihr hsub.2]

/-- **F. William Lawvere's Categorical Fixed-Point Theorem (1969)**:
    If there exists a surjection `g : A → (A → B)` (or even weak point-surjectivity),
    then **every** endomap `f : B → B` possesses a fixed point `b = f b`.
    This single diagonal strange loop simultaneously yields:
    * **Gödel's Diagonal Lemma (1931)** (taking `f` to be a syntactic meta-predicate on sentences),
    * **Cantor's Theorem (1891)** (taking `B = Bool` or `B = Prop` with fixed-point-free negation). -/
theorem lawvere_fixed_point {A : Type*} {B : Type*}
    (g : A → (A → B)) (hsurj : Function.Surjective g) (f : B → B) :
    ∃ b : B, f b = b := by
  let diag : A → B := fun a => f (g a a)
  rcases hsurj diag with ⟨a₀, ha₀⟩
  refine ⟨g a₀ a₀, ?_⟩
  have hval : g a₀ a₀ = diag a₀ := congrFun ha₀ a₀
  exact hval.symm

/-- **Cantor's Diagonal No-Surjection Corollary** deduced instantaneously from `lawvere_fixed_point`:
    Because negation `Bool.not : Bool → Bool` has no fixed point, no type `A` can surject onto `A → Bool`. -/
theorem cantor_no_surjection_bool (A : Type*) (g : A → (A → Bool)) :
    ¬ Function.Surjective g := by
  intro hsurj
  rcases lawvere_fixed_point g hsurj Bool.not with ⟨b, hb⟩
  cases b <;> simp at hb

theorem cantor_no_surjection_prop (A : Type*) (g : A → (A → Prop)) :
    ¬ Function.Surjective g := by
  intro hsurj
  rcases lawvere_fixed_point g hsurj Not with ⟨P, hP⟩
  have hiff : (¬ P) ↔ P := Iff.of_eq hP
  exact not_iff_self hiff

end MathSpirals.Vol8Metamathematics
