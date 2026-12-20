{-# OPTIONS --safe --without-K #-}

-- | Volume II: 3D Space Spirals & Helices (Exhibits 12 - 18).
--   Constructive 3D differential/algebraic invariants and historical discovery records.

module Vol2Space where

open import Core.Prelude

module SpaceTheory (S : TrigHypSpace) where
  open TrigHypSpace S

  Point3D : Set
  Point3D = Carrier × (Carrier × Carrier)

  mk3D : Carrier → Carrier → Carrier → Point3D
  mk3D x y z = (x , (y , z))

  dot3D : Point3D → Point3D → Carrier
  dot3D (x₁ , (y₁ , z₁)) (x₂ , (y₂ , z₂)) =
    ((x₁ *# x₂) +# (y₁ *# y₂)) +# (z₁ *# z₂)

  normSq3D : Point3D → Carrier
  normSq3D v = dot3D v v

  -- 12. Circular Helix (Apollonius c. 200 BC, Frenet 1847, Serret 1851)
  --     γ(t) = (R cos t, R sin t, h t), velocity γ'(t) = (-R sin t, R cos t, h).
  circularHelix : Carrier → Carrier → Carrier → Point3D
  circularHelix R h t = mk3D (R *# cosR t) (R *# sinR t) (h *# t)

  circularHelixVelocity : Carrier → Carrier → Carrier → Point3D
  circularHelixVelocity R h t = mk3D (- (R *# sinR t)) (R *# cosR t) h

  -- Theorem (Constant Helical Speed Squared ||γ'(t)||^2 = R^2 + h^2):
  circular-helix-speed-sq : ∀ R h t →
    normSq3D (circularHelixVelocity R h t) ≡ sq R +# sq h
  circular-helix-speed-sq R h t =
    begin
      ((sq (- (R *# sinR t))) +# (sq (R *# cosR t))) +# sq h
        ≡⟨ cong (λ w → (w +# sq (R *# cosR t)) +# sq h) (neg-sq (R *# sinR t)) ⟩
      ((sq (R *# sinR t)) +# (sq (R *# cosR t))) +# sq h
        ≡⟨ cong (λ w → w +# sq h) (+-comm (sq (R *# sinR t)) (sq (R *# cosR t))) ⟩
      ((sq (R *# cosR t)) +# (sq (R *# sinR t))) +# sq h
        ≡⟨ cong (λ w → w +# sq h) (polar-norm-sq R t) ⟩
      sq R +# sq h ∎

  -- 13. Generalized Helix / Lancret Curve (Michel Ange Lancret, 1802):
  --     τ(s) = slope · κ(s) implies constant torsion-to-curvature cross-product invariant.
  lancret-cross-ratio-invariant : ∀ slope κ₁ κ₂ τ₁ τ₂ →
    (τ₁ ≡ slope *# κ₁) → (τ₂ ≡ slope *# κ₂) →
    τ₁ *# κ₂ ≡ τ₂ *# κ₁
  lancret-cross-ratio-invariant slope κ₁ κ₂ τ₁ τ₂ eq₁ eq₂ =
    begin
      τ₁ *# κ₂           ≡⟨ cong (λ w → w *# κ₂) eq₁ ⟩
      (slope *# κ₁) *# κ₂ ≡⟨ *-assoc slope κ₁ κ₂ ⟩
      slope *# (κ₁ *# κ₂) ≡⟨ cong (λ w → slope *# w) (*-comm κ₁ κ₂) ⟩
      slope *# (κ₂ *# κ₁) ≡⟨ sym (*-assoc slope κ₂ κ₁) ⟩
      (slope *# κ₂) *# κ₁ ≡⟨ cong (λ w → w *# κ₁) (sym eq₂) ⟩
      τ₂ *# κ₁           ∎

  -- 14. Spherical Loxodrome / Rhumb Line (Pedro Nunes 1537, Gerardus Mercator 1569)
  --     γ(θ) = (sech(kθ) cos θ, sech(kθ) sin θ, tanh(kθ)).
  sphericalLoxodrome : Carrier → Carrier → Point3D
  sphericalLoxodrome k θ =
    let u = k *# θ in
    mk3D (sechR u *# cosR θ) (sechR u *# sinR θ) (tanhR u)

  -- Theorem (Spherical Loxodrome Lies Strictly on the Unit 2-Sphere S^2):
  loxodrome-on-unit-sphere : ∀ k θ →
    normSq3D (sphericalLoxodrome k θ) ≡ 1#
  loxodrome-on-unit-sphere k θ =
    let u = k *# θ in
    begin
      ((sq (sechR u *# cosR θ)) +# (sq (sechR u *# sinR θ))) +# sq (tanhR u)
        ≡⟨ cong (λ w → w +# sq (tanhR u)) (polar-norm-sq (sechR u) θ) ⟩
      sq (sechR u) +# sq (tanhR u)
        ≡⟨ hyp-sech-tanh u ⟩
      1# ∎

  -- 15. Conical Spiral (Pappus of Alexandria c. 340 AD, Torricelli 1644)
  --     γ(θ) = (r cos θ, r sin θ, c · r).
  conicalSpiral : Carrier → Carrier → Carrier → Point3D
  conicalSpiral c r θ = mk3D (r *# cosR θ) (r *# sinR θ) (c *# r)

  -- Theorem (Conical Manifold Constraint c^2 (x^2 + y^2) = z^2):
  conical-manifold-invariant : ∀ c r θ →
    let (x , (y , z)) = conicalSpiral c r θ in
    sq c *# (sq x +# sq y) ≡ sq z
  conical-manifold-invariant c r θ =
    begin
      sq c *# ((sq (r *# cosR θ)) +# (sq (r *# sinR θ)))
        ≡⟨ cong (λ w → sq c *# w) (polar-norm-sq r θ) ⟩
      (c *# c) *# (r *# r)
        ≡⟨ *-assoc c c (r *# r) ⟩
      c *# (c *# (r *# r))
        ≡⟨ cong (λ w → c *# w) (sym (*-assoc c r r)) ⟩
      c *# ((c *# r) *# r)
        ≡⟨ cong (λ w → c *# (w *# r)) (*-comm c r) ⟩
      c *# ((r *# c) *# r)
        ≡⟨ cong (λ w → c *# w) (*-assoc r c r) ⟩
      c *# (r *# (c *# r))
        ≡⟨ sym (*-assoc c r (c *# r)) ⟩
      sq (c *# r) ∎

  -- 16. (p, q)-Toroidal Spiral & Torus Knot (Poincare, Wirtinger 1905, Dehn 1910)
  --     ρ(t) = R + r cos(qt), z(t) = r sin(qt).
  toroidalRadial : Carrier → Carrier → Carrier → Carrier
  toroidalRadial R r φ = R +# (r *# cosR φ)

  toroidalHeight : Carrier → Carrier → Carrier
  toroidalHeight r φ = r *# sinR φ

  -- Theorem (Torus Cross-Section Invariant (ρ - R)^2 + z^2 = r^2):
  toroidal-surface-invariant : ∀ R r φ →
    sq (toroidalRadial R r φ -# R) +# sq (toroidalHeight r φ) ≡ sq r
  toroidal-surface-invariant R r φ =
    begin
      sq ((R +# (r *# cosR φ)) -# R) +# sq (r *# sinR φ)
        ≡⟨ cong (λ w → sq w +# sq (r *# sinR φ)) (add-sub-cancelˡ R (r *# cosR φ)) ⟩
      sq (r *# cosR φ) +# sq (r *# sinR φ)
        ≡⟨ polar-norm-sq r φ ⟩
      sq r ∎

  -- 17. DNA Antiparallel Double Helix (Franklin, Watson & Crick, 1953)
  --     Major groove + Minor groove angular partition Δφ + (2π - Δφ) = 2π.
  dnaMajorGroove : Carrier → Carrier
  dnaMajorGroove Δφ = 2π# -# Δφ

  -- Theorem (Angular Groove Conservation of B-DNA Double Helix):
  dna-groove-conservation : ∀ Δφ → Δφ +# dnaMajorGroove Δφ ≡ 2π#
  dna-groove-conservation Δφ =
    begin
      Δφ +# (2π# -# Δφ)      ≡⟨ cong (λ w → Δφ +# w) (sub-def 2π# Δφ) ⟩
      Δφ +# (2π# +# (- Δφ))  ≡⟨ cong (λ w → Δφ +# w) (+-comm 2π# (- Δφ)) ⟩
      Δφ +# ((- Δφ) +# 2π#)  ≡⟨ sym (+-assoc Δφ (- Δφ) 2π#) ⟩
      (Δφ +# (- Δφ)) +# 2π#  ≡⟨ cong (λ w → w +# 2π#) (+-invʳ Δφ) ⟩
      0# +# 2π#              ≡⟨ +-zeroˡ 2π# ⟩
      2π#                    ∎

  -- 18. Superhelix / Coiled Coil (Francis Crick & Linus Pauling, 1953)
  --     In an orthonormal normal-binormal frame (N, B) with ⟨N,N⟩=1, ⟨B,B⟩=1, ⟨N,B⟩=0,
  --     the secondary helical displacement a·cos(ωt)·N + a·sin(ωt)·B has norm^2 = a^2.
  superhelix-tubular-radius : ∀ a ωt →
    (sq (a *# cosR ωt)) +# (sq (a *# sinR ωt)) ≡ sq a
  superhelix-tubular-radius a ωt = polar-norm-sq a ωt

-- ============================================================================
-- Historical & Mathematical Metadata for Exhibits 12 - 18
-- ============================================================================

meta12-Helix : SpiralExhibitMeta
meta12-Helix = mkMeta "12" "12-circular-helix" "Vol. II · 3D Space"
  "Circular Helix"
  "Apollonius of Perga, J. F. Frenet & J. A. Serret" "c. 200 BC / 1847"
  "γ(t) = (R cos t, R sin t, h t)\nκ = const ,  τ = const"
  "Investigated by Apollonius in his lost treatise 'On the Cochlias' for screw mechanisms, and characterized by Frenet (1847) and Serret (1851) via constant κ and τ."

meta13-Lancret : SpiralExhibitMeta
meta13-Lancret = mkMeta "13" "13-lancret-helix" "Vol. II · 3D Space"
  "Generalized Helix (Lancret Curve)"
  "Michel Ange Lancret & Barré de Saint-Venant" "1802 / 1845"
  "⟨T(s), u⟩ = cos α\n⇔  τ(s) / κ(s) = cot α"
  "Presented by Lancret to the French Institute in 1802 and first proved in full rigor by Saint-Venant (1845): constant tangent inclination iff torsion/curvature is constant."

meta14-Loxodrome : SpiralExhibitMeta
meta14-Loxodrome = mkMeta "14" "14-spherical-loxodrome" "Vol. II · 3D Space"
  "Spherical Loxodrome (Rhumb Line)"
  "Pedro Nunes & Gerardus Mercator" "1537 / 1569"
  "γ(θ) = (sech(kθ)cos θ, sech(kθ)sin θ,\n  tanh(kθ))"
  "Pedro Nunes discovered in 1537 that sailing at a constant compass bearing spirals infinitely toward the poles rather than following a great circle, inspiring Mercator's 1569 map."

meta15-Conical : SpiralExhibitMeta
meta15-Conical = mkMeta "15" "15-conical-spiral" "Vol. II · 3D Space"
  "Conical Spiral"
  "Pappus of Alexandria & Evangelista Torricelli" "c. 340 AD / 1644"
  "γ(θ) = (r(θ)cos θ, r(θ)sin θ, c·r(θ))"
  "Lifts planar Archimedean and logarithmic spirals onto a right circular cone, realized in nature by turritellid gastropod shells and wideband conical spiral antennas."

meta16-TorusKnot : SpiralExhibitMeta
meta16-TorusKnot = mkMeta "16" "16-toroidal-knot" "Vol. II · 3D Space"
  "(p, q)-Toroidal Spiral & Torus Knot"
  "Henri Poincaré, Wilhelm Wirtinger & Max Dehn" "1895 / 1910"
  "γ(t) = ((R + r cos qt)cos pt,\n  (R + r cos qt)sin pt, r sin qt)"
  "Winds p times toroidally and q times poloidally on T²; closed into a torus knot when p/q ∈ ℚ (classified by Dehn 1910) and dense Kronecker foliation when irrational."

meta17-DNA : SpiralExhibitMeta
meta17-DNA = mkMeta "17" "17-dna-double-helix" "Vol. II · 3D Space"
  "DNA Antiparallel Double Helix"
  "Rosalind Franklin, James Watson & Francis Crick" "1953"
  "γ₁,₂(t) = (R cos(t + φ₁,₂),\n  R sin(t + φ₁,₂), h t) ,  Δφ ≠ π"
  "Decoded in 1953 from Franklin and Gosling's X-ray Photo 51: its hallmark helical cross and missing 4th layer line revealed two coaxial strands offset asymmetrically into major/minor grooves."

meta18-Superhelix : SpiralExhibitMeta
meta18-Superhelix = mkMeta "18" "18-superhelix" "Vol. II · 3D Space"
  "Superhelix (Coiled Coil)"
  "Francis Crick & Linus Pauling" "1953"
  "γ(t) = γ₀(t) + a·(cos(ωt) N(t)\n  + sin(ωt) B(t))"
  "Independently formulated in 1953 by Francis Crick and Linus Pauling to explain α-keratin diffraction: a secondary helix wound along the Frenet normal-binormal frame of a primary helix."
