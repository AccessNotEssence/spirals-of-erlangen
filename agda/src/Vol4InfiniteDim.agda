{-# OPTIONS --safe --without-K #-}

-- | Volume IV: Infinite-Dimensional & Hilbert-Space Spirals (Exhibits 21 - 23).
--   von Neumann-Schoenberg screw lines, Wiener/fractional Brownian helices in L^2(Omega),
--   and multi-mode quantum unitary evolution in l^2(N).

module Vol4InfiniteDim where

open import Core.Prelude

-- ============================================================================
-- 1. Abstract Unitary Hilbert Flow & von Neumann-Schoenberg Screw Lines (#21, #22)
-- ============================================================================

record HilbertFlowModel : Set₁ where
  field
    scalarRing : CommRing
  open CommRing scalarRing public

  field
    H            : Set
    _+H_         : H → H → H
    inner        : H → H → Carrier
    normSqH      : H → Carrier
    chordSq      : H → H → Carrier
    U            : Carrier → H → H

    -- Group homomorphism U(h + t) = U(h) ∘ U(t) & unitary isometry
    U-hom        : ∀ h t ψ → U (h +# t) ψ ≡ U h (U t ψ)
    U-isometry   : ∀ h ψ₁ ψ₂ → chordSq (U h ψ₁) (U h ψ₂) ≡ chordSq ψ₁ ψ₂

    -- Pythagorean law for orthogonal increments in H: ⟨u, v⟩ = 0 ⇒ ||u + v||^2 = ||u||^2 + ||v||^2
    pythagoreanH : ∀ u v → inner u v ≡ 0# → normSqH (u +H v) ≡ normSqH u +# normSqH v

  -- 21. Hilbert Space Screw Line / Helix: f(t) = U(t) ψ₀
  hilbertScrewLine : H → Carrier → H
  hilbertScrewLine ψ₀ t = U t ψ₀

  -- Theorem (Kolmogorov 1940 / von Neumann-Schoenberg 1941 Shift-Invariant Chord Law):
  -- Every 1-parameter unitary orbit in a Hilbert space has translation-invariant chords!
  schoenberg-chord-invariance : ∀ ψ₀ h t s →
    chordSq (hilbertScrewLine ψ₀ (h +# t)) (hilbertScrewLine ψ₀ (h +# s))
      ≡ chordSq (hilbertScrewLine ψ₀ t) (hilbertScrewLine ψ₀ s)
  schoenberg-chord-invariance ψ₀ h t s =
    begin
      chordSq (U (h +# t) ψ₀) (U (h +# s) ψ₀)
        ≡⟨ cong₂ chordSq (U-hom h t ψ₀) (U-hom h s ψ₀) ⟩
      chordSq (U h (U t ψ₀)) (U h (U s ψ₀))
        ≡⟨ U-isometry h (U t ψ₀) (U s ψ₀) ⟩
      chordSq (U t ψ₀) (U s ψ₀) ∎

  -- 22. Wiener & Fractional Brownian Helix in L^2(Omega):
  -- Theorem (Kolmogorov's Orthogonal-Increment Right-Angle Helix Theorem, H = 1/2):
  -- Because independent Brownian increments Δ₁ = B(s) - B(r) and Δ₂ = B(t) - B(s)
  -- satisfy E[Δ₁ Δ₂] = 0, the curve turns by 90 degrees at every scale in L^2(Omega)!
  wiener-orthogonal-helix : ∀ Δ₁ Δ₂ → inner Δ₁ Δ₂ ≡ 0# →
    normSqH (Δ₁ +H Δ₂) ≡ normSqH Δ₁ +# normSqH Δ₂
  wiener-orthogonal-helix = pythagoreanH

-- ============================================================================
-- 2. Quantum Unitary Evolution Spiral in Spectral l^2 (#23)
-- ============================================================================

module QuantumSpiralTheory (S : TrigHypSpace) where
  open TrigHypSpace S

  -- A spectral mode pairs real amplitude c_n with energy eigenvalue E_n.
  -- Under e^{-i E_n t}, c_n maps to the complex component (c_n cos(E_n t), -c_n sin(E_n t)).
  evolveMode : Carrier → (Carrier × Carrier) → (Carrier × Carrier)
  evolveMode t (cₙ , Eₙ) =
    let phase = Eₙ *# t in
    (cₙ *# cosR phase , - (cₙ *# sinR phase))

  modeProb : (Carrier × Carrier) → Carrier
  modeProb (re , im) = sq re +# sq im

  -- Theorem (Single-Eigenmode Unitary Probability Conservation):
  eigenmode-prob-conserved : ∀ t cₙ Eₙ →
    modeProb (evolveMode t (cₙ , Eₙ)) ≡ sq cₙ
  eigenmode-prob-conserved t cₙ Eₙ =
    let phase = Eₙ *# t in
    begin
      sq (cₙ *# cosR phase) +# sq (- (cₙ *# sinR phase))
        ≡⟨ cong (λ w → sq (cₙ *# cosR phase) +# w) (neg-sq (cₙ *# sinR phase)) ⟩
      sq (cₙ *# cosR phase) +# sq (cₙ *# sinR phase)
        ≡⟨ polar-norm-sq cₙ phase ⟩
      sq cₙ ∎

  -- Total l^2 norm squared across an arbitrary spectral tower of N eigenmodes.
  totalEvolvedNormSq : Carrier → List (Carrier × Carrier) → Carrier
  totalEvolvedNormSq _ []             = 0#
  totalEvolvedNormSq t (m ∷ modes)    = modeProb (evolveMode t m) +# totalEvolvedNormSq t modes

  totalInitialNormSq : List (Carrier × Carrier) → Carrier
  totalInitialNormSq []               = 0#
  totalInitialNormSq ((cₙ , _) ∷ ms)  = sq cₙ +# totalInitialNormSq ms

  -- Theorem (Multi-Mode Schrodinger-Stone Unitary Norm Conservation):
  -- As the state vector spirals across arbitrarily many orthogonal frequency planes in l^2,
  -- its total norm squared remains invariant for all t.
  quantum-spiral-norm-conservation : ∀ t modes →
    totalEvolvedNormSq t modes ≡ totalInitialNormSq modes
  quantum-spiral-norm-conservation _ [] = refl
  quantum-spiral-norm-conservation t ((cₙ , Eₙ) ∷ ms) =
    cong₂ _+#_ (eigenmode-prob-conserved t cₙ Eₙ) (quantum-spiral-norm-conservation t ms)

-- ============================================================================
-- Historical & Mathematical Metadata for Exhibits 21 - 23
-- ============================================================================

meta21-Schoenberg : SpiralExhibitMeta
meta21-Schoenberg = mkMeta "21" "21-hilbert-schoenberg" "Vol. IV · Infinite-Dim (ℋ)"
  "Hilbert Space Screw Line (von Neumann–Schoenberg Helix)"
  "Andrey Kolmogorov, John von Neumann & I. J. Schoenberg" "1940 / 1941"
  "‖f(t + h) - f(s + h)‖_ℋ\n  = ‖f(t) - f(s)‖_ℋ"
  "In 1940–1941 Kolmogorov, von Neumann, and Schoenberg classified all isometric helices in infinite-dimensional Hilbert space via spectral Bochner measures."

meta22-Brownian : SpiralExhibitMeta
meta22-Brownian = mkMeta "22" "22-brownian-helix" "Vol. IV · Infinite-Dim (L²)"
  "Wiener & Fractional Brownian Helix in L²(Ω)"
  "Norbert Wiener, Andrey Kolmogorov & Benoit Mandelbrot" "1923 / 1940 / 1968"
  "‖B_H(t) - B_H(s)‖_{L²(Ω)} = |t - s|^H\nH ∈ (0, 1)"
  "Kolmogorov realized in 1940 that stochastic Brownian motion is a deterministic geometrical helix in L²(Ω) turning at 90° everywhere; Mandelbrot & Van Ness (1968) generalized it to H ∈ (0,1)."

meta23-Quantum : SpiralExhibitMeta
meta23-Quantum = mkMeta "23" "23-quantum-unitary" "Vol. IV · Infinite-Dim (ℓ²)"
  "Quantum Unitary Evolution Spiral"
  "Erwin Schrödinger & Marshall H. Stone" "1926 / 1932"
  "|ψ(t)⟩ = exp(-iHt)|ψ₀⟩\n  = ∑ c_n exp(-i E_n t)|n⟩ ∈ ℓ²"
  "By Stone's 1932 theorem on 1-parameter unitary groups, Schrödinger's time evolution traces an infinite-dimensional quasi-periodic isometric helix on the Hilbert sphere in ℓ²."
