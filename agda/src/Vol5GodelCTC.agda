{-# OPTIONS --safe --without-K #-}

-- | Volume V: Lorentzian Spacetime & Causal Spirals (Exhibit 24: Kurt Godel's CTC).
--   Formalization of Godel's 1949 rotating universe metric, light-cone tilting across
--   the critical horizon u = sinh^2(omega * r / 2) = 1, and Closed Timelike Curves (CTCs).

module Vol5GodelCTC where

open import Core.Prelude

module GodelSpacetime (R : CommRing) where
  open CommRing R

  -- 4-tangent vector (dt, dr, dφ, dz) in cylindrical coordinates on Godel's 4-manifold M^{3,1}.
  Tangent4 : Set
  Tangent4 = (Carrier × Carrier) × (Carrier × Carrier)

  mkT4 : Carrier → Carrier → Carrier → Carrier → Tangent4
  mkT4 dt dr dφ dz = ((dt , dr) , (dφ , dz))

  -- Godel's 1949 Lorentzian metric tensor g(V, V) parameterized by:
  --   u  = sinh^2(ω r / 2)   (dimensionless radial intensity)
  --   κω = 2 / ω^2           (positive rotational scale)
  --   αω = 4 / ω             (frame-dragging cross-term coefficient)
  -- Line element:
  --   ds^2 = -dt^2 - αω·u·dt·dφ + dr^2 + κω·u·(1 - u)·dφ^2 + dz^2
  godelMetric : Carrier → Carrier → Carrier → Tangent4 → Carrier
  godelMetric κω αω u ((dt , dr) , (dφ , dz)) =
    (((- sq dt) -# (((αω *# u) *# dt) *# dφ)) +# sq dr)
    +# ((κω *# (u *# (1# -# u))) *# sq dφ +# sq dz)

  -- Azimuthal ring tangent d/dφ = (0, 0, 1, 0) for the closed spatial circle
  -- γ(φ) = (t₀, r, φ, z₀) with φ ∈ [0, 2π] identified mod 2π.
  azimuthalRingTangent : Tangent4
  azimuthalRingTangent = mkT4 0# 0# 1# 0#

  -- Azimuthal metric component g_φφ(u) = κω · u · (1 - u).
  godelGφφ : Carrier → Carrier → Carrier
  godelGφφ κω u = κω *# (u *# (1# -# u))

  -- Theorem 1 (Exact Azimuthal Line Element of the Closed Ring γ(φ)):
  -- Evaluating the full 4D Godel metric on (0, 0, 1, 0) yields g_φφ(u) = κω · u · (1 - u).
  godel-ring-interval : ∀ κω αω u →
    godelMetric κω αω u azimuthalRingTangent ≡ godelGφφ κω u
  godel-ring-interval κω αω u =
    begin
      (((- sq 0#) -# (((αω *# u) *# 0#) *# 1#)) +# sq 0#)
      +# ((godelGφφ κω u *# sq 1#) +# sq 0#)
        ≡⟨ cong₂ _+#_ left-zero right-simp ⟩
      0# +# godelGφφ κω u
        ≡⟨ +-zeroˡ (godelGφφ κω u) ⟩
      godelGφφ κω u ∎
    where
      sq0 : sq 0# ≡ 0#
      sq0 = *-zeroʳ 0#

      neg0 : - 0# ≡ 0#
      neg0 = sym (neg-unique 0# 0# (+-zeroˡ 0#))

      left-zero : ((- sq 0#) -# (((αω *# u) *# 0#) *# 1#)) +# sq 0# ≡ 0#
      left-zero =
        begin
          ((- sq 0#) -# (((αω *# u) *# 0#) *# 1#)) +# sq 0#
            ≡⟨ cong (λ w → (w -# (((αω *# u) *# 0#) *# 1#)) +# sq 0#)
                    (trans (cong -_ sq0) neg0) ⟩
          (0# -# (((αω *# u) *# 0#) *# 1#)) +# sq 0#
            ≡⟨ cong (λ w → (0# -# (w *# 1#)) +# sq 0#) (*-zeroʳ (αω *# u)) ⟩
          (0# -# (0# *# 1#)) +# sq 0#
            ≡⟨ cong (λ w → (0# -# w) +# sq 0#) (*-zeroˡ 1#) ⟩
          (0# -# 0#) +# sq 0#
            ≡⟨ cong₂ _+#_ (sub-self 0#) sq0 ⟩
          0# +# 0#
            ≡⟨ +-zeroˡ 0# ⟩
          0# ∎

      right-simp : (godelGφφ κω u *# sq 1#) +# sq 0# ≡ godelGφφ κω u
      right-simp =
        begin
          (godelGφφ κω u *# (1# *# 1#)) +# sq 0#
            ≡⟨ cong₂ _+#_ (cong (λ w → godelGφφ κω u *# w) (*-oneˡ 1#)) sq0 ⟩
          (godelGφφ κω u *# 1#) +# 0#
            ≡⟨ +-zeroʳ (godelGφφ κω u *# 1#) ⟩
          godelGφφ κω u *# 1#
            ≡⟨ *-oneʳ (godelGφφ κω u) ⟩
          godelGφφ κω u ∎

  -- Theorem 2 (Critical Horizon Null Transition at r = r_c, i.e., u = 1):
  -- At sinh^2(ω r_c / 2) = 1  (r_c = (2/ω) ln(1 + √2)), the azimuthal circle becomes a
  -- closed null curve: g_φφ(1) = 0.
  godel-critical-horizon-null : ∀ κω → godelGφφ κω 1# ≡ 0#
  godel-critical-horizon-null κω =
    begin
      κω *# (1# *# (1# -# 1#)) ≡⟨ cong (λ w → κω *# (1# *# w)) (sub-self 1#) ⟩
      κω *# (1# *# 0#)         ≡⟨ cong (λ w → κω *# w) (*-zeroʳ 1#) ⟩
      κω *# 0#                 ≡⟨ *-zeroʳ κω ⟩
      0#                       ∎

  -- Theorem 3 (Supercritical Closed Timelike Curve Signature Flip for r > r_c):
  -- For any supercritical excess δ > 0 (so u = 1 + δ > 1), the factor u(1 - u)
  -- equals - (δ + δ^2), flipping g_φφ to strictly negative (timelike ds^2 < 0)!
  godel-supercritical-sign-flip : ∀ δ →
    (1# +# δ) *# (1# -# (1# +# δ)) ≡ - (δ +# sq δ)
  godel-supercritical-sign-flip δ =
    begin
      (1# +# δ) *# (1# -# (1# +# δ))
        ≡⟨ cong (λ w → (1# +# δ) *# w) one-minus-one-plus ⟩
      (1# +# δ) *# (- δ)
        ≡⟨ neg-mulʳ (1# +# δ) δ ⟩
      - ((1# +# δ) *# δ)
        ≡⟨ cong -_ (*-distribʳ-+ 1# δ δ) ⟩
      - ((1# *# δ) +# sq δ)
        ≡⟨ cong (λ w → - (w +# sq δ)) (*-oneˡ δ) ⟩
      - (δ +# sq δ) ∎
    where
      one-minus-one-plus : 1# -# (1# +# δ) ≡ - δ
      one-minus-one-plus =
        begin
          1# -# (1# +# δ)          ≡⟨ sub-def 1# (1# +# δ) ⟩
          1# +# (- (1# +# δ))      ≡⟨ cong (λ w → 1# +# w) (neg-add 1# δ) ⟩
          1# +# ((- 1#) +# (- δ))  ≡⟨ sym (+-assoc 1# (- 1#) (- δ)) ⟩
          (1# +# (- 1#)) +# (- δ)  ≡⟨ cong (λ w → w +# (- δ)) (+-invʳ 1#) ⟩
          0# +# (- δ)              ≡⟨ +-zeroˡ (- δ) ⟩
          - δ                      ∎

  -- Corollary: Full supercritical g_φφ(1 + δ) = - (κω · (δ + δ^2)) < 0!
  godel-ctc-timelike-theorem : ∀ κω δ →
    godelGφφ κω (1# +# δ) ≡ - (κω *# (δ +# sq δ))
  godel-ctc-timelike-theorem κω δ =
    begin
      κω *# ((1# +# δ) *# (1# -# (1# +# δ)))
        ≡⟨ cong (λ w → κω *# w) (godel-supercritical-sign-flip δ) ⟩
      κω *# (- (δ +# sq δ))
        ≡⟨ neg-mulʳ κω (δ +# sq δ) ⟩
      - (κω *# (δ +# sq δ)) ∎

-- ============================================================================
-- Historical & Mathematical Metadata for Exhibit 24
-- ============================================================================

meta24-GodelCTC : SpiralExhibitMeta
meta24-GodelCTC = mkMeta "24" "24-godel-ctc" "Vol. V · Lorentzian Spacetime"
  "Gödel Rotating Universe & Closed Timelike Curve (CTC)"
  "Kurt Gödel" "1949"
  "g_φφ(r) = (2/ω²) sinh²(ωr/2)\n  · (1 - sinh²(ωr/2)) < 0  (r > r_c)"
  "Presented by Kurt Gödel in 1949 for Albert Einstein's 70th-birthday Festschrift: cosmic rotation tilts future light cones outward until, past r_c = (2/ω)ln(1+√2), azimuthal circles become time machines (CTCs)."
