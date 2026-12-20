{-# OPTIONS --safe --without-K #-}

-- | Volume I: Planar & Complex Spirals (Exhibits 01 - 11).
--   Constructive definitions, invariant theorems, and historical discovery records.

module Vol1Planar where

open import Core.Prelude

-- ============================================================================
-- Part A. Discrete & Arithmetic Planar Spirals (Fibonacci, Theodorus, Ulam)
-- ============================================================================

-- Exhibit 06 (Discrete foundation): Fibonacci sequence F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n.
fib : Nat → Nat
fib zero            = zero
fib (suc zero)      = 1
fib (suc (suc n))   = fib (suc n) + fib n

fib-recurrence : ∀ n → fib (suc (suc n)) ≡ fib (suc n) + fib n
fib-recurrence _ = refl

fib-7-is-13 : fib 7 ≡ 13
fib-7-is-13 = refl

fib-10-is-55 : fib 10 ≡ 55
fib-10-is-55 = refl

-- Exhibit 09: Spiral of Theodorus (Theodorus of Cyrene, c. 5th century BC).
-- Right-triangle Pythagorean recurrence: r_0^2 = 0, r_{n+1}^2 = r_n^2 + 1.
theodorusRadSq : Nat → Nat
theodorusRadSq zero    = zero
theodorusRadSq (suc n) = theodorusRadSq n + 1

-- Theorem: The n-th vertex of Theodorus's spiral has exact squared radius r_n^2 = n,
-- providing Theodorus's geometric construction of sqrt(2), sqrt(3), ..., sqrt(17).
theodorus-radSq-exact : (n : Nat) → theodorusRadSq n ≡ n
theodorus-radSq-exact zero    = refl
theodorus-radSq-exact (suc n) =
  begin
    theodorusRadSq n + 1 ≡⟨ cong (λ k → k + 1) (theodorus-radSq-exact n) ⟩
    n + 1                ≡⟨ +-comm-Nat n 1 ⟩
    suc n                ∎

-- Exhibit 10: Ulam Prime Spiral (Stanislaw Ulam, 1963).
-- Square lattice shell side length (2k + 1) and maximum integer (2k + 1)^2 on shell k.
ulamShellSide : Nat → Nat
ulamShellSide k = (2 * k) + 1

ulamShellMax : Nat → Nat
ulamShellMax k = ulamShellSide k * ulamShellSide k

ulam-shell-3-corner : ulamShellMax 3 ≡ 49
ulam-shell-3-corner = refl

-- Euler's prime-rich quadratic diagonal n^2 + n + 41 (Leonhard Euler, 1772),
-- appearing as one of the sharpest diagonal rays in Ulam's spiral.
eulerPrimeDiagonal : Nat → Nat
eulerPrimeDiagonal n = (n * n) + n + 41

-- Constructive bounded divisor test for natural primality (used both for theorems & SVG).
private
  -- Exact trial modulus via repeated subtraction (pattern-matched for lazy JS branching)
  remNat : Nat → Nat → Nat → Nat
  remNat zero    r _ = r
  remNat (suc f) r d with r < d
  ... | true  = r
  ... | false = remNat f (r - d) d

  hasFactorFrom : Nat → Nat → Nat → Bool
  hasFactorFrom zero    _ _ = false
  hasFactorFrom (suc f) d n with n < (d * d)
  ... | true  = false
  ... | false with (remNat n n d) == 0
  ...   | true  = true
  ...   | false = hasFactorFrom f (suc d) n

isPrimeNat : Nat → Bool
isPrimeNat zero          = false
isPrimeNat (suc zero)    = false
isPrimeNat (suc (suc m)) = not (hasFactorFrom (suc (suc m)) 2 (suc (suc m)))

-- Machine-checked verification that Euler's diagonal hits primes consecutively:
euler-diag-0-prime : isPrimeNat (eulerPrimeDiagonal 0) ≡ true
euler-diag-0-prime = refl

euler-diag-1-prime : isPrimeNat (eulerPrimeDiagonal 1) ≡ true
euler-diag-1-prime = refl

euler-diag-2-prime : isPrimeNat (eulerPrimeDiagonal 2) ≡ true
euler-diag-2-prime = refl

euler-diag-3-prime : isPrimeNat (eulerPrimeDiagonal 3) ≡ true
euler-diag-3-prime = refl

-- ============================================================================
-- Part B. Continuous & Complex Planar Spirals over Any TrigHypSpace
-- ============================================================================

module PlanarTheory (S : TrigHypSpace) where
  open TrigHypSpace S

  Point2D : Set
  Point2D = Carrier × Carrier

  polarToCart : Carrier → Carrier → Point2D
  polarToCart r θ = (r *# cosR θ , r *# sinR θ)

  -- 01. Archimedean Spiral: r(θ) = a + b·θ (Archimedes of Syracuse, c. 225 BC)
  archimedeanR : Carrier → Carrier → Carrier → Carrier
  archimedeanR a b θ = a +# (b *# θ)

  -- Theorem (Constant Turn Separation): r(θ + 2π) - r(θ) = b · 2π.
  archimedean-turn-spacing : ∀ a b θ →
    archimedeanR a b (θ +# 2π#) -# archimedeanR a b θ ≡ b *# 2π#
  archimedean-turn-spacing a b θ =
    begin
      (a +# (b *# (θ +# 2π#))) -# (a +# (b *# θ))
        ≡⟨ cong (λ w → (a +# w) -# (a +# (b *# θ))) (*-distribˡ-+ b θ 2π#) ⟩
      (a +# ((b *# θ) +# (b *# 2π#))) -# (a +# (b *# θ))
        ≡⟨ cong (λ w → w -# (a +# (b *# θ))) (sym (+-assoc a (b *# θ) (b *# 2π#))) ⟩
      ((a +# (b *# θ)) +# (b *# 2π#)) -# (a +# (b *# θ))
        ≡⟨ add-sub-cancelˡ (a +# (b *# θ)) (b *# 2π#) ⟩
      b *# 2π# ∎

  -- 02. Fermat's Parabolic Spiral: r^2 = a^2 · θ, dual arms ±r (Pierre de Fermat, 1636)
  fermatRadSq : Carrier → Carrier → Carrier
  fermatRadSq a θ = sq a *# θ

  fermatPosArm : Carrier → Carrier → Point2D
  fermatPosArm r θ = polarToCart r θ

  fermatNegArm : Carrier → Carrier → Point2D
  fermatNegArm r θ = polarToCart (- r) θ

  -- Theorem (Central Origin Symmetry of Fermat's Dual Arms):
  fermat-central-symmetry : ∀ r θ →
    fermatNegArm r θ ≡ (- fst (fermatPosArm r θ) , - snd (fermatPosArm r θ))
  fermat-central-symmetry r θ =
    cong₂ _,_ (neg-mulˡ r (cosR θ)) (neg-mulˡ r (sinR θ))

  -- Theorem (Equal Annular Sweep Law — basis of Vogel's 1979 sunflower packing model):
  fermat-annular-area : ∀ a θ Δ →
    fermatRadSq a (θ +# Δ) -# fermatRadSq a θ ≡ sq a *# Δ
  fermat-annular-area a θ Δ =
    begin
      (sq a *# (θ +# Δ)) -# (sq a *# θ)
        ≡⟨ cong (λ w → w -# (sq a *# θ)) (*-distribˡ-+ (sq a) θ Δ) ⟩
      ((sq a *# θ) +# (sq a *# Δ)) -# (sq a *# θ)
        ≡⟨ add-sub-cancelˡ (sq a *# θ) (sq a *# Δ) ⟩
      sq a *# Δ ∎

  -- 03. Hyperbolic Spiral: r(θ) = a / θ (Pierre Varignon, 1704)
  hyperbolicR : Carrier → Carrier → Carrier
  hyperbolicR a θ = a *# invR θ

  -- Theorem (Constant Polar Product Invariant r(θ)·θ = a):
  hyperbolic-product-invariant : ∀ a θ → (invR θ *# θ ≡ 1#) →
    hyperbolicR a θ *# θ ≡ a
  hyperbolic-product-invariant a θ inv-law =
    begin
      (a *# invR θ) *# θ ≡⟨ *-assoc a (invR θ) θ ⟩
      a *# (invR θ *# θ) ≡⟨ cong (λ w → a *# w) inv-law ⟩
      a *# 1#            ≡⟨ *-oneʳ a ⟩
      a                  ∎

  -- 04. Lituus Spiral: r^2 · θ = a^2 (Roger Cotes, 1722)
  lituusRadSq : Carrier → Carrier → Carrier
  lituusRadSq a θ = sq a *# invR θ

  -- Theorem (Constant Circular Sector Area Invariant r^2(θ)·θ = a^2):
  lituus-sector-invariant : ∀ a θ → (invR θ *# θ ≡ 1#) →
    lituusRadSq a θ *# θ ≡ sq a
  lituus-sector-invariant a θ inv-law =
    begin
      (sq a *# invR θ) *# θ ≡⟨ *-assoc (sq a) (invR θ) θ ⟩
      sq a *# (invR θ *# θ) ≡⟨ cong (λ w → sq a *# w) inv-law ⟩
      sq a *# 1#            ≡⟨ *-oneʳ (sq a) ⟩
      sq a                  ∎

  -- 05. Logarithmic Spiral (Spira Mirabilis): r(θ) = a · exp(b·θ)
  --     (Rene Descartes 1638, Evangelista Torricelli 1645, Jacob Bernoulli 1692)
  logarithmicR : Carrier → Carrier → Carrier → Carrier
  logarithmicR a b θ = a *# expR (b *# θ)

  -- Theorem (Bernoulli Self-Similarity Group Law):
  -- Rotating by angle α is strictly equivalent to radial dilation by exp(b·α)!
  logarithmic-self-similarity : ∀ a b θ α →
    logarithmicR a b (θ +# α) ≡ expR (b *# α) *# logarithmicR a b θ
  logarithmic-self-similarity a b θ α =
    begin
      a *# expR (b *# (θ +# α))
        ≡⟨ cong (λ w → a *# expR w) (*-distribˡ-+ b θ α) ⟩
      a *# expR ((b *# θ) +# (b *# α))
        ≡⟨ cong (λ w → a *# w) (exp-hom (b *# θ) (b *# α)) ⟩
      a *# (expR (b *# θ) *# expR (b *# α))
        ≡⟨ cong (λ w → a *# w) (*-comm (expR (b *# θ)) (expR (b *# α))) ⟩
      a *# (expR (b *# α) *# expR (b *# θ))
        ≡⟨ sym (*-assoc a (expR (b *# α)) (expR (b *# θ))) ⟩
      (a *# expR (b *# α)) *# expR (b *# θ)
        ≡⟨ cong (λ w → w *# expR (b *# θ)) (*-comm a (expR (b *# α))) ⟩
      (expR (b *# α) *# a) *# expR (b *# θ)
        ≡⟨ *-assoc (expR (b *# α)) a (expR (b *# θ)) ⟩
      expR (b *# α) *# (a *# expR (b *# θ)) ∎

  -- 06. Golden & Fibonacci Continuous Limit: φ^2 = φ + 1 quarter-turn scaling
  -- Theorem (Continuous Fibonacci Recurrence of Golden Quarter-Turns):
  -- Two quarter-turns by φ equal the sum of one quarter-turn and the initial radius!
  golden-half-turn-recurrence : ∀ φ r₀ → (sq φ ≡ φ +# 1#) →
    φ *# (φ *# r₀) ≡ (φ *# r₀) +# r₀
  golden-half-turn-recurrence φ r₀ φ-law =
    begin
      φ *# (φ *# r₀)         ≡⟨ sym (*-assoc φ φ r₀) ⟩
      sq φ *# r₀             ≡⟨ cong (λ w → w *# r₀) φ-law ⟩
      (φ +# 1#) *# r₀        ≡⟨ *-distribʳ-+ φ 1# r₀ ⟩
      (φ *# r₀) +# (1# *# r₀) ≡⟨ cong (λ w → (φ *# r₀) +# w) (*-oneˡ r₀) ⟩
      (φ *# r₀) +# r₀        ∎

  -- 07. Euler / Cornu Clothoid: intrinsic Cesaro equation κ(s) = a · s
  --     (Jacob Bernoulli 1694, Leonhard Euler 1744, Fresnel 1818, Cornu 1874)
  clothoidCurvature : Carrier → Carrier → Carrier
  clothoidCurvature a s = a *# s

  clothoid-inflection-at-origin : ∀ a → clothoidCurvature a 0# ≡ 0#
  clothoid-inflection-at-origin a = *-zeroʳ a

  clothoid-antisymmetry : ∀ a s → clothoidCurvature a (- s) ≡ - clothoidCurvature a s
  clothoid-antisymmetry a s = neg-mulʳ a s

  -- 08. Cotes's Central-Force Spiral (Roger Cotes 1722, Isaac Newton Principia):
  --     Binet orbital operator L_k(u, u'') = u'' + (1 - k^2) u under F(r) ~ -1/r^3.
  cotesBinetResidual : Carrier → Carrier → Carrier → Carrier
  cotesBinetResidual kSq u u'' = u'' +# ((1# -# kSq) *# u)

  -- Theorem: At critical angular-momentum balance k^2 = 1, linear u(θ) = c·θ
  -- (u'' = 0, i.e. the hyperbolic spiral r = 1/(c·θ)) satisfies Binet's equation identically.
  cotes-critical-threshold : ∀ u → cotesBinetResidual 1# u 0# ≡ 0#
  cotes-critical-threshold u =
    begin
      0# +# ((1# -# 1#) *# u) ≡⟨ +-zeroˡ ((1# -# 1#) *# u) ⟩
      (1# -# 1#) *# u         ≡⟨ cong (λ w → w *# u) (sub-self 1#) ⟩
      0# *# u                 ≡⟨ *-zeroˡ u ⟩
      0#                      ∎

  -- 11. Mobius Loxodromic Spiral & Smith Chart (Mobius 1855, Phillip H. Smith 1939):
  --     Reflection map Γ(R + iX) = ((R - 1) + iX) / ((R + 1) + iX).
  smithDenomNormSq : Carrier → Carrier → Carrier
  smithDenomNormSq R X = sq (R +# 1#) +# sq X

  smithNumerNormSq : Carrier → Carrier → Carrier
  smithNumerNormSq R X = sq (R -# 1#) +# sq X

  -- Theorem (Smith Chart Conformal Half-Plane Identity):
  -- |z + 1|^2 - |z - 1|^2 = 4 · Re(z), explaining why passive impedances (Re(z) > 0)
  -- spiral strictly inside the unit disk (|z - 1|^2 < |z + 1|^2, i.e. |Γ(z)| < 1)!
  smith-chart-norm-difference : ∀ R X →
    smithDenomNormSq R X -# smithNumerNormSq R X ≡ 4# *# R
  smith-chart-norm-difference R X =
    begin
      (sq (R +# 1#) +# sq X) -# (sq (R -# 1#) +# sq X)
        ≡⟨ sub-cancel-offsetʳ (sq (R +# 1#)) (sq (R -# 1#)) (sq X) ⟩
      sq (R +# 1#) -# sq (R -# 1#)
        ≡⟨ sym (diff-of-squares (R +# 1#) (R -# 1#)) ⟩
      ((R +# 1#) +# (R -# 1#)) *# ((R +# 1#) -# (R -# 1#))
        ≡⟨ cong₂ _*#_ sum-lem diff-lem ⟩
      (2# *# R) *# 2#
        ≡⟨ *-comm (2# *# R) 2# ⟩
      2# *# (2# *# R)
        ≡⟨ sym (*-assoc 2# 2# R) ⟩
      (2# *# 2#) *# R
        ≡⟨ cong (λ w → w *# R) two-times-two ⟩
      4# *# R ∎
    where
      two-times-two : 2# *# 2# ≡ 4#
      two-times-two =
        begin
          2# *# (1# +# 1#)        ≡⟨ *-distribˡ-+ 2# 1# 1# ⟩
          (2# *# 1#) +# (2# *# 1#) ≡⟨ cong₂ _+#_ (*-oneʳ 2#) (*-oneʳ 2#) ⟩
          2# +# 2#                ∎

      sum-lem : (R +# 1#) +# (R -# 1#) ≡ 2# *# R
      sum-lem =
        begin
          (R +# 1#) +# (R -# 1#)      ≡⟨ cong (λ w → (R +# 1#) +# w) (sub-def R 1#) ⟩
          (R +# 1#) +# (R +# (- 1#))  ≡⟨ cong (λ w → (R +# 1#) +# w) (+-comm R (- 1#)) ⟩
          (R +# 1#) +# ((- 1#) +# R)  ≡⟨ +-assoc R 1# ((- 1#) +# R) ⟩
          R +# (1# +# ((- 1#) +# R))  ≡⟨ cong (λ w → R +# w) (sym (+-assoc 1# (- 1#) R)) ⟩
          R +# ((1# +# (- 1#)) +# R)  ≡⟨ cong (λ w → R +# (w +# R)) (+-invʳ 1#) ⟩
          R +# (0# +# R)              ≡⟨ cong (λ w → R +# w) (+-zeroˡ R) ⟩
          R +# R                      ≡⟨ cong₂ _+#_ (sym (*-oneˡ R)) (sym (*-oneˡ R)) ⟩
          (1# *# R) +# (1# *# R)      ≡⟨ sym (*-distribʳ-+ 1# 1# R) ⟩
          2# *# R                     ∎

      diff-lem : (R +# 1#) -# (R -# 1#) ≡ 2#
      diff-lem =
        begin
          (R +# 1#) -# (R -# 1#)          ≡⟨ sub-def (R +# 1#) (R -# 1#) ⟩
          (R +# 1#) +# (- (R -# 1#))      ≡⟨ cong (λ w → (R +# 1#) +# (- w)) (sub-def R 1#) ⟩
          (R +# 1#) +# (- (R +# (- 1#)))  ≡⟨ cong (λ w → (R +# 1#) +# w) (neg-add R (- 1#)) ⟩
          (R +# 1#) +# ((- R) +# (- (- 1#)))
            ≡⟨ cong (λ w → (R +# 1#) +# ((- R) +# w)) (neg-invol 1#) ⟩
          (R +# 1#) +# ((- R) +# 1#)      ≡⟨ cong (λ w → w +# ((- R) +# 1#)) (+-comm R 1#) ⟩
          (1# +# R) +# ((- R) +# 1#)      ≡⟨ +-assoc 1# R ((- R) +# 1#) ⟩
          1# +# (R +# ((- R) +# 1#))      ≡⟨ cong (λ w → 1# +# w) (sym (+-assoc R (- R) 1#)) ⟩
          1# +# ((R +# (- R)) +# 1#)      ≡⟨ cong (λ w → 1# +# (w +# 1#)) (+-invʳ R) ⟩
          1# +# (0# +# 1#)                ≡⟨ cong (λ w → 1# +# w) (+-zeroˡ 1#) ⟩
          2#                              ∎

-- ============================================================================
-- Part C. Historical & Mathematical Metadata for Exhibits 01 - 11
-- ============================================================================

meta01-Archimedean : SpiralExhibitMeta
meta01-Archimedean = mkMeta "01" "01-archimedean" "Vol. I · Planar"
  "Archimedean Spiral"
  "Conon of Samos & Archimedes of Syracuse" "c. 225 BC"
  "r(θ) = a + bθ"
  "Proposed by Conon of Samos and solved rigorously by Archimedes in 'On Spirals' (c. 225 BC) via exhaustion to square the circle and trisect angles."

meta02-Fermat : SpiralExhibitMeta
meta02-Fermat = mkMeta "02" "02-fermat" "Vol. I · Planar"
  "Fermat's Parabolic Spiral"
  "Pierre de Fermat" "1636"
  "r² = a²θ  (r = ±a√θ)"
  "Introduced by Fermat in a 1636 letter to Marin Mersenne as the polar analogue of the parabola; later recognized by H. Vogel (1979) in sunflower phyllotaxis."

meta03-Hyperbolic : SpiralExhibitMeta
meta03-Hyperbolic = mkMeta "03" "03-hyperbolic" "Vol. I · Planar"
  "Hyperbolic Spiral"
  "Pierre Varignon & Johann Bernoulli" "1704"
  "r(θ) = a / θ"
  "Studied by Pierre Varignon in 1704 and Johann Bernoulli (1710–1713) as the circle-inversion dual of Archimedes' spiral, possessing a finite horizontal asymptote y = a."

meta04-Lituus : SpiralExhibitMeta
meta04-Lituus = mkMeta "04" "04-lituus" "Vol. I · Planar"
  "Lituus Spiral"
  "Roger Cotes & Colin Maclaurin" "1722"
  "r²θ = a²"
  "Discovered by Roger Cotes in 'Harmonia Mensurarum' (published posthumously 1722) and named 'Lituus' by Maclaurin after the curved augural staff of ancient Rome."

meta05-Logarithmic : SpiralExhibitMeta
meta05-Logarithmic = mkMeta "05" "05-logarithmic" "Vol. I · Planar"
  "Logarithmic Spiral (Spira Mirabilis)"
  "René Descartes, Evangelista Torricelli & Jacob Bernoulli" "1638 / 1692"
  "r(θ) = a · exp(bθ)"
  "First analyzed by Descartes (1638) as an equiangular trajectory and rectified by Torricelli (1645); Jacob Bernoulli (1692) named it Spira Mirabilis ('Eadem mutata resurgo')."

meta06-Golden : SpiralExhibitMeta
meta06-Golden = mkMeta "06" "06-golden-fibonacci" "Vol. I · Planar"
  "Golden & Fibonacci Spiral"
  "Leonardo of Pisa (Fibonacci) & Jacques Binet" "1202 / 1843"
  "F_{n+2} = F_{n+1} + F_n\n→  r(θ) = a · φ^(2θ/π)"
  "Bridges Fibonacci's 1202 'Liber Abaci' recurrence with the self-similar logarithmic spiral expanding by the golden ratio φ = (1+√5)/2 every quarter turn."

meta07-Clothoid : SpiralExhibitMeta
meta07-Clothoid = mkMeta "07" "07-euler-clothoid" "Vol. I · Planar"
  "Euler / Cornu Spiral (Clothoid)"
  "Jacob Bernoulli, Leonhard Euler, A.-J. Fresnel & M. A. Cornu" "1744 / 1874"
  "κ(s) = a · s\n(C(s), S(s)) = ∫(cos t²/2, sin t²/2)dt"
  "Posed via elastic-beam bending by Jacob Bernoulli (1694), solved by Euler (1744), rediscovered in optical diffraction by Fresnel (1818), and plotted by Cornu (1874)."

meta08-Cotes : SpiralExhibitMeta
meta08-Cotes = mkMeta "08" "08-cotes" "Vol. I · Planar"
  "Cotes's Central-Force Spiral"
  "Isaac Newton & Roger Cotes" "1687 / 1722"
  "1/r = A·cosh(kθ)  |  A·sinh(kθ)\n    | A·exp(kθ)"
  "Classified by Roger Cotes (1722) extending Newton's 'Principia' Book I Prop. IX: the complete family of particle orbits under an inverse-cube central force F ∝ -1/r³."

meta09-Theodorus : SpiralExhibitMeta
meta09-Theodorus = mkMeta "09" "09-theodorus" "Vol. I · Planar"
  "Spiral of Theodorus"
  "Theodorus of Cyrene & Philip J. Davis" "c. 5th c. BC"
  "r₁ = 1 ,  r_{n+1}² = r_n² + 1\n⇒  r_n = √n"
  "Recorded in Plato's 'Theaetetus': Theodorus proved the irrationality of √3 through √17 by adjoining unit-leg right triangles into a discrete polygonal spiral."

meta10-Ulam : SpiralExhibitMeta
meta10-Ulam = mkMeta "10" "10-ulam-prime" "Vol. I · Planar"
  "Ulam Prime Spiral"
  "Stanisław Ulam" "1963"
  "ℕ ≅ ℤ²  square lattice spiral\nprimes cluster on  4n² + bn + c"
  "Doodled by Stanisław Ulam during a 1963 scientific talk and computed on MANIAC II, revealing striking diagonal alignments of primes along quadratic polynomials."

meta11-Smith : SpiralExhibitMeta
meta11-Smith = mkMeta "11" "11-mobius-smith" "Vol. I · Complex"
  "Möbius Loxodromic Spiral & Smith Chart"
  "August Ferdinand Möbius & Phillip H. Smith" "1855 / 1939"
  "Γ(z) = (z - 1)/(z + 1)\nz(ℓ) = 1 + z₀ · exp((-α + iβ)ℓ)"
  "Unites Möbius's 1855 conformal loxodromic transformations on ℂP¹ with Phillip H. Smith's 1939 Bell Labs impedance chart where lossy transmission lines spiral to center."
