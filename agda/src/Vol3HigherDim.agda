{-# OPTIONS --safe --without-K #-}

-- | Volume III: Higher-Dimensional Spirals in R^{2k} and S^3 (Exhibits 19 - 20).
--   Lie one-parameter multi-frequency orbits and the Hopf fibration spiral.

module Vol3HigherDim where

open import Core.Prelude

module HigherDimTheory (S : TrigHypSpace) where
  open TrigHypSpace S

  Vec2 : Set
  Vec2 = Carrier × Carrier

  Vec4 : Set
  Vec4 = Vec2 × Vec2

  normSq2 : Vec2 → Carrier
  normSq2 (x , y) = sq x +# sq y

  normSq4 : Vec4 → Carrier
  normSq4 (u , v) = normSq2 u +# normSq2 v

  -- 19. Multi-Frequency Lie Orbit Spiral in R^{2k} (Sophus Lie 1870s, Camille Jordan)
  --     Block-diagonal action exp(tA)(u, v) = (e^{α₁ t} R(ω₁ t) u, e^{α₂ t} R(ω₂ t) v).
  rot2D : Carrier → Vec2 → Vec2
  rot2D θ (x , y) =
    ( (cosR θ *# x) -# (sinR θ *# y)
    , (sinR θ *# x) +# (cosR θ *# y) )

  scale2D : Carrier → Vec2 → Vec2
  scale2D λs (x , y) = (λs *# x , λs *# y)

  lieMultiSpiral4D : Carrier → Carrier → Carrier → Carrier → Carrier → Vec4 → Vec4
  lieMultiSpiral4D α₁ ω₁ α₂ ω₂ t (u , v) =
    ( scale2D (expR (α₁ *# t)) (rot2D (ω₁ *# t) u)
    , scale2D (expR (α₂ *# t)) (rot2D (ω₂ *# t) v) )

  -- Theorem (Lie Group Multiplicative Scaling Law on Each Orthogonal 2-Plane):
  scale2D-comp : ∀ a b v → scale2D (a *# b) v ≡ scale2D a (scale2D b v)
  scale2D-comp a b (x , y) =
    cong₂ _,_ (*-assoc a b x) (*-assoc a b y)

  -- Theorem (Pure Multi-Frequency Orthogonal Orbit Lies on the Clifford Torus R₁ × R₂ in R^4):
  -- For seed ((R₁, 0), (R₂, 0)) and zero damping (α₁ = α₂ = 0), ||γ(t)||^2 = R₁^2 + R₂^2.
  cliffordTorusSpiral : Carrier → Carrier → Carrier → Carrier → Carrier → Vec4
  cliffordTorusSpiral R₁ R₂ ω₁ ω₂ t =
    ( (R₁ *# cosR (ω₁ *# t) , R₁ *# sinR (ω₁ *# t))
    , (R₂ *# cosR (ω₂ *# t) , R₂ *# sinR (ω₂ *# t)) )

  clifford-spiral-on-S3-sphere : ∀ R₁ R₂ ω₁ ω₂ t →
    normSq4 (cliffordTorusSpiral R₁ R₂ ω₁ ω₂ t) ≡ sq R₁ +# sq R₂
  clifford-spiral-on-S3-sphere R₁ R₂ ω₁ ω₂ t =
    cong₂ _+#_ (polar-norm-sq R₁ (ω₁ *# t)) (polar-norm-sq R₂ (ω₂ *# t))

  -- 20. Hopf Fibration Spiral on S^3 ⊂ C^2 (Heinz Hopf, 1931)
  --     z(t) = (cos η · e^{i ω₁ t}, sin η · e^{i ω₂ t}) ∈ C^2 ≅ R^4.
  hopfSpiralS3 : Carrier → Carrier → Carrier → Carrier → Vec4
  hopfSpiralS3 η ω₁ ω₂ t =
    cliffordTorusSpiral (cosR η) (sinR η) ω₁ ω₂ t

  -- Theorem (Hopf Spiral Strictly Inhabits the Unit 3-Sphere S^3 ⊂ R^4):
  hopf-spiral-unit-norm : ∀ η ω₁ ω₂ t →
    normSq4 (hopfSpiralS3 η ω₁ ω₂ t) ≡ 1#
  hopf-spiral-unit-norm η ω₁ ω₂ t =
    begin
      normSq4 (hopfSpiralS3 η ω₁ ω₂ t) ≡⟨ clifford-spiral-on-S3-sphere (cosR η) (sinR η) ω₁ ω₂ t ⟩
      sq (cosR η) +# sq (sinR η)       ≡⟨ pythagorean η ⟩
      1#                               ∎

  -- Theorem (Hopf Latitude Projection Invariant):
  -- Under the Hopf map π_Hopf(z₁, z₂) = (2 Re(z₁ z̄₂), 2 Im(z₁ z̄₂), |z₁|^2 - |z₂|^2),
  -- the third coordinate (latitude height on S^2) is cos^2(η) - sin^2(η),
  -- completely independent of t when ω₁, ω₂ wind along the fiber!
  hopfLatitudeZ : Vec4 → Carrier
  hopfLatitudeZ (z₁ , z₂) = normSq2 z₁ -# normSq2 z₂

  hopf-spiral-constant-latitude : ∀ η ω₁ ω₂ t →
    hopfLatitudeZ (hopfSpiralS3 η ω₁ ω₂ t) ≡ sq (cosR η) -# sq (sinR η)
  hopf-spiral-constant-latitude η ω₁ ω₂ t =
    cong₂ _-#_ (polar-norm-sq (cosR η) (ω₁ *# t)) (polar-norm-sq (sinR η) (ω₂ *# t))

-- ============================================================================
-- Historical & Mathematical Metadata for Exhibits 19 - 20
-- ============================================================================

meta19-LieMulti : SpiralExhibitMeta
meta19-LieMulti = mkMeta "19" "19-lie-multifrequency" "Vol. III · Higher-Dim"
  "Multi-Frequency Lie Orbit Spiral in ℝ²ᵏ"
  "Sophus Lie & Camille Jordan" "1870s"
  "γ(t) = exp(tA)v\n  = ⊕ e^(α_j t) R(ω_j t) v_j ∈ ℝ²ᵏ"
  "By Jordan-Chevalley decomposition of Lie algebra generators A ∈ 𝔰𝔬(2k) ⊕ ℝI, generic 1-parameter orbits in 2k dimensions rotate simultaneously in k orthogonal 2-planes."

meta20-Hopf : SpiralExhibitMeta
meta20-Hopf = mkMeta "20" "20-hopf-fibration" "Vol. III · Higher-Dim (S³)"
  "Hopf Fibration Spiral on S³ ⊂ ℂ²"
  "Heinz Hopf" "1931"
  "γ(t) = (cos η · e^(iω₁t),\n  sin η · e^(iω₂t)) ∈ S³ → S²"
  "Heinz Hopf stunned topology in 1931 by discovering a non-nullhomotopic map S³ → S² whose fibers are linked great circles; stereographic projection to ℝ³ reveals nested Villarceau-torus spirals."
