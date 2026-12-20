{-# OPTIONS --safe --without-K #-}

-- | Volume VIII: Arithmetic, Non-Archimedean & Metamathematical Horizons (Batch 1: Exhibits 31 - 33).
--
--   * #31 : Klein Sails & Caroline Series — Continued Fractions as GL(2, ℤ) & Hyperbolic Spirals
--   * #32 : Gabriel Lamé's Euclidean Fibonacci Bound (1844) & L^p Superellipse Spiral (1818)
--   * #33 : Kurt Hensel, Leopold Vietoris & David van Dantzig — The p-adic Solenoid & Ultrametric Tree

module Vol8ArithmeticHorizons where

open import Core.Prelude
open import Vol1Planar

-- ============================================================================
-- Exhibit 31: Klein Sails & Caroline Series — Continued Fractions & GL(2, ℤ)
--   (Felix Klein 1895, Caroline Series 1985)
-- ============================================================================

module KleinSailsTheory (R : CommRing) where
  open CommRing R

  -- 2x2 matrices ((a, b), (c, d)) over any commutative ring R
  Mat2 : Set
  Mat2 = (Carrier × Carrier) × (Carrier × Carrier)

  mat2Id : Mat2
  mat2Id = ((1# , 0#) , (0# , 1#))

  mat2Mul : Mat2 → Mat2 → Mat2
  mat2Mul ((a₁ , b₁) , (c₁ , d₁)) ((a₂ , b₂) , (c₂ , d₂)) =
    ( ((a₁ *# a₂) +# (b₁ *# c₂) , (a₁ *# b₂) +# (b₁ *# d₂))
    , ((c₁ *# a₂) +# (d₁ *# c₂) , (c₁ *# b₂) +# (d₁ *# d₂)) )

  mat2Det : Mat2 → Carrier
  mat2Det ((a , b) , (c , d)) = (a *# d) -# (b *# c)

  -- Elementary continued-fraction step matrix M(a) = [[a, 1], [1, 0]] ∈ GL(2, ℤ)
  cfStepMat : Carrier → Mat2
  cfStepMat a = ((a , 1#) , (1# , 0#))

  -- Classical convergent recurrence on ((p_n, p_{n-1}), (q_n, q_{n-1}))
  cfConvergentStep : Carrier → Mat2 → Mat2
  cfConvergentStep a ((p₁ , p₀) , (q₁ , q₀)) =
    (((a *# p₁) +# p₀ , p₁) , ((a *# q₁) +# q₀ , q₁))

  -- Theorem 31.1 (Continued-Fraction Convergent Step Equals 2x2 Matrix Multiplication):
  -- Advancing convergents (p_{n+1} = a p_n + p_{n-1}, q_{n+1} = a q_n + q_{n-1}) coincides
  -- identically with right multiplication C_n · M(a)!
  cf-step-is-mat2Mul : ∀ a C →
    mat2Mul C (cfStepMat a) ≡ cfConvergentStep a C
  cf-step-is-mat2Mul a ((p₁ , p₀) , (q₁ , q₀)) =
    cong₂ _,_
      (cong₂ _,_
        (cong₂ _+#_ (*-comm p₁ a) (*-oneʳ p₀))
        (trans (cong₂ _+#_ (*-oneʳ p₁) (*-zeroʳ p₀)) (+-zeroʳ p₁)))
      (cong₂ _,_
        (cong₂ _+#_ (*-comm q₁ a) (*-oneʳ q₀))
        (trans (cong₂ _+#_ (*-oneʳ q₁) (*-zeroʳ q₀)) (+-zeroʳ q₁)))

  private
    neg-sub-swap : ∀ x y → y -# x ≡ - (x -# y)
    neg-sub-swap x y =
      begin
        y -# x              ≡⟨ sub-def y x ⟩
        y +# (- x)          ≡⟨ +-comm y (- x) ⟩
        (- x) +# y          ≡⟨ cong (λ w → (- x) +# w) (sym (neg-invol y)) ⟩
        (- x) +# (- (- y))  ≡⟨ sym (neg-add x (- y)) ⟩
        - (x +# (- y))      ≡⟨ cong -_ (sym (sub-def x y)) ⟩
        - (x -# y)          ∎

  -- Theorem 31.2 (Alternating Unimodular Determinant Flip):
  -- Every continued-fraction step flips the sign of det(C): det(C · M(a)) = - det(C),
  -- explaining why even and odd Klein Sail vertices alternate strictly across the ray y = α x!
  cf-step-det-alternates : ∀ a C →
    mat2Det (mat2Mul C (cfStepMat a)) ≡ - (mat2Det C)
  cf-step-det-alternates a ((p₁ , p₀) , (q₁ , q₀)) =
    let K = (a *# p₁) *# q₁ in
    begin
      mat2Det (mat2Mul ((p₁ , p₀) , (q₁ , q₀)) (cfStepMat a))
        ≡⟨ cong mat2Det (cf-step-is-mat2Mul a ((p₁ , p₀) , (q₁ , q₀))) ⟩
      (((a *# p₁) +# p₀) *# q₁) -# (p₁ *# ((a *# q₁) +# q₀))
        ≡⟨ cong₂ _-#_
             (trans (*-distribʳ-+ (a *# p₁) p₀ q₁) (+-comm K (p₀ *# q₁)))
             (trans (*-distribˡ-+ p₁ (a *# q₁) q₀)
               (trans (cong (λ w → w +# (p₁ *# q₀))
                        (trans (sym (*-assoc p₁ a q₁)) (cong (λ u → u *# q₁) (*-comm p₁ a))))
                      (+-comm K (p₁ *# q₀)))) ⟩
      ((p₀ *# q₁) +# K) -# ((p₁ *# q₀) +# K)
        ≡⟨ sub-cancel-offsetʳ (p₀ *# q₁) (p₁ *# q₀) K ⟩
      (p₀ *# q₁) -# (p₁ *# q₀)
        ≡⟨ neg-sub-swap (p₁ *# q₀) (p₀ *# q₁) ⟩
      - ((p₁ *# q₀) -# (p₀ *# q₁)) ∎

  -- Product of an arbitrary finite chain of partial quotients [a₀; a₁, …, a_{n-1}]
  cfMatChain : Mat2 → List Carrier → Mat2
  cfMatChain C []       = C
  cfMatChain C (a ∷ as) = cfMatChain (mat2Mul C (cfStepMat a)) as

  cf-chain-det-sq-preserved : ∀ C as →
    sq (mat2Det (cfMatChain C as)) ≡ sq (mat2Det C)
  cf-chain-det-sq-preserved _ [] = refl
  cf-chain-det-sq-preserved C (a ∷ as) =
    begin
      sq (mat2Det (cfMatChain (mat2Mul C (cfStepMat a)) as))
        ≡⟨ cf-chain-det-sq-preserved (mat2Mul C (cfStepMat a)) as ⟩
      sq (mat2Det (mat2Mul C (cfStepMat a)))
        ≡⟨ cong sq (cf-step-det-alternates a C) ⟩
      sq (- (mat2Det C))
        ≡⟨ neg-sq (mat2Det C) ⟩
      sq (mat2Det C) ∎

  mat2Id-det : mat2Det mat2Id ≡ 1#
  mat2Id-det =
    begin
      (1# *# 1#) -# (0# *# 0#) ≡⟨ cong₂ _-#_ (*-oneˡ 1#) (*-zeroˡ 0#) ⟩
      1# -# 0#                 ≡⟨ sub-def 1# 0# ⟩
      1# +# (- 0#)             ≡⟨ cong (λ w → 1# +# w) (sym (neg-unique 0# 0# (+-zeroˡ 0#))) ⟩
      1# +# 0#                 ≡⟨ +-zeroʳ 1# ⟩
      1#                       ∎

  -- Theorem 31.3 (GL(2, R) Unimodularity of All Continued-Fraction Convergents):
  -- For any partial-quotient sequence `as`, (p_n q_{n-1} - p_{n-1} q_n)² ≡ 1.
  cf-convergents-unimodular-sq : ∀ (as : List Carrier) →
    sq (mat2Det (cfMatChain mat2Id as)) ≡ 1#
  cf-convergents-unimodular-sq as =
    begin
      sq (mat2Det (cfMatChain mat2Id as)) ≡⟨ cf-chain-det-sq-preserved mat2Id as ⟩
      sq (mat2Det mat2Id)                 ≡⟨ cong sq mat2Id-det ⟩
      sq 1#                               ≡⟨ *-oneˡ 1# ⟩
      1#                                  ∎

-- ============================================================================
-- Exhibit 32: Gabriel Lamé's Euclidean Fibonacci Bound & L^p Superellipse
--   (Gabriel Lamé 1818 & 1844)
-- ============================================================================

-- Part A: Constructive Fibonacci Euclidean Step Counter (Lamé 1844)
lameFibPair : Nat → (Nat × Nat)
lameFibPair n = (fib (suc (suc n)) , fib (suc n))

-- Theorem 32.1 (Unit-Quotient Fibonacci Euclidean Step):
-- Every consecutive Fibonacci pair (F_{n+3}, F_{n+2}) decomposes as 1 · F_{n+2} + F_{n+1},
-- realizing the slowest-possible remainder decay in Euclid's algorithm!
lame-fib-unit-quotient-step : (n : Nat) →
  fst (lameFibPair (suc n)) ≡ snd (lameFibPair (suc n)) + snd (lameFibPair n)
lame-fib-unit-quotient-step _ = refl

private
  remEuclid : Nat → Nat → Nat → Nat
  remEuclid zero    r _ = r
  remEuclid (suc f) r b with r < b
  ... | true  = r
  ... | false = remEuclid f (r - b) b

  euclidCountAux : Nat → Nat → Nat → Nat
  euclidCountAux zero    _ _       = zero
  euclidCountAux (suc _) _ zero    = zero
  euclidCountAux (suc f) a (suc b) = suc (euclidCountAux f (suc b) (remEuclid a a (suc b)))

-- Exact constructive Euclidean division step counter on ℕ
euclidStepsNat : Nat → Nat → Nat
euclidStepsNat a b = euclidCountAux a a b

-- Certified worst-case Fibonacci step counts: euclidStepsNat F_{n+2} F_{n+1} ≡ n
lame-fib-steps-1 : euclidStepsNat 2 1 ≡ 1
lame-fib-steps-1 = refl

lame-fib-steps-5 : euclidStepsNat 13 8 ≡ 5
lame-fib-steps-5 = refl

lame-fib-steps-7 : euclidStepsNat 34 21 ≡ 7
lame-fib-steps-7 = refl

-- Part B: Algebraic L^p Lamé Superellipse Curve |x/a|^p + |y/b|^p = 1 (Lamé 1818)
module LameSuperellipseTheory (S : TrigHypSpace) where
  open TrigHypSpace S

  -- Normalized Lamé L^p profile: given root operator rootP(u) = u^(1/p) inverse to powP(w) = w^p,
  -- (X(θ), Y(θ)) = ((cos²θ)^(1/p), (sin²θ)^(1/p)) traces |x/a|^p + |y/b|^p = 1.
  lameNormalizedCurve : (Carrier → Carrier) → Carrier → (Carrier × Carrier)
  lameNormalizedCurve rootP θ = (rootP (sq (cosR θ)) , rootP (sq (sinR θ)))

  -- Theorem 32.2 (Universal Lamé L^p Superellipse Identity):
  lame-superellipse-Lp-invariant :
    (powP rootP : Carrier → Carrier) →
    (∀ u → powP (rootP u) ≡ u) →
    ∀ θ →
      let (X , Y) = lameNormalizedCurve rootP θ in
      powP X +# powP Y ≡ 1#
  lame-superellipse-Lp-invariant powP rootP invLaw θ =
    begin
      powP (rootP (sq (cosR θ))) +# powP (rootP (sq (sinR θ)))
        ≡⟨ cong₂ _+#_ (invLaw (sq (cosR θ))) (invLaw (sq (sinR θ))) ⟩
      sq (cosR θ) +# sq (sinR θ)
        ≡⟨ pythagorean θ ⟩
      1# ∎

  -- Concrete non-convex instantiation p = 1/2 (4-cusped Astroid: x/a = cos⁴θ, y/b = sin⁴θ):
  lameAstroidNormalized : Carrier → (Carrier × Carrier)
  lameAstroidNormalized = lameNormalizedCurve sq

-- ============================================================================
-- Exhibit 33: The p-adic Solenoid & Non-Archimedean Ultrametric Spiral
--   (Kurt Hensel 1897, Leopold Vietoris 1927, David van Dantzig 1930)
-- ============================================================================

module PadicSolenoidTheory (R : CommRing) where
  open CommRing R

  -- Degree-p covering projection π_p(θ) = p · θ in the inverse tower … → ℝ/p^{n+1}ℤ → ℝ/p^nℤ
  solenoidCoverMap : Carrier → Carrier → Carrier
  solenoidCoverMap p θ = p *# θ

  -- Theorem 33.1 (Multiplicative Tower Composability π_p ∘ π_q = π_{p·q}):
  solenoid-tower-comp : ∀ p q θ →
    solenoidCoverMap p (solenoidCoverMap q θ) ≡ solenoidCoverMap (p *# q) θ
  solenoid-tower-comp p q θ = sym (*-assoc p q θ)

  -- Coherent 3-level thread in Σ_p = lim_← S¹
  record SolenoidThread3 (p : Carrier) : Set where
    constructor mkThread3
    field
      θ₀   : Carrier
      θ₁   : Carrier
      θ₂   : Carrier
      coh₀ : solenoidCoverMap p θ₁ ≡ θ₀
      coh₁ : solenoidCoverMap p θ₂ ≡ θ₁

  -- Theorem 33.2 (Two-Stage Inverse-Limit Projection p² · θ₂ ≡ θ₀):
  solenoid-thread-two-stage : ∀ {p} (t : SolenoidThread3 p) →
    (sq p) *# SolenoidThread3.θ₂ t ≡ SolenoidThread3.θ₀ t
  solenoid-thread-two-stage {p} t =
    begin
      (p *# p) *# θ₂ ≡⟨ *-assoc p p θ₂ ⟩
      p *# (p *# θ₂) ≡⟨ cong (λ w → p *# w) coh₁ ⟩
      p *# θ₁        ≡⟨ coh₀ ⟩
      θ₀             ∎
    where open SolenoidThread3 t

  -- Hensel p-adic digit expansion partial sum S_{n+1} = S_n + d_{n+1} · p^{n+1}
  henselPartialStep : Carrier → Carrier → Carrier → Carrier
  henselPartialStep Sₙ digit pPow = Sₙ +# (digit *# pPow)

  -- Theorem 33.3 (Bruhat-Tits Tree Ultrametric Branch Difference):
  -- Advancing from depth n to n+1 in the p-adic tree perturbs S_n by an exact multiple of p^{n+1}.
  hensel-tree-branch-diff : ∀ Sₙ digit pPow →
    henselPartialStep Sₙ digit pPow -# Sₙ ≡ digit *# pPow
  hensel-tree-branch-diff Sₙ digit pPow = add-sub-cancelˡ Sₙ (digit *# pPow)

-- ============================================================================
-- Historical & Mathematical Metadata for Exhibits 31 - 33
-- ============================================================================

meta31-KleinSails : SpiralExhibitMeta
meta31-KleinSails = mkMeta "31" "31-klein-sails-hyperbolic" "Vol. VIII · Arithmetic Horizons"
  "Klein Sails & Hyperbolic Continued-Fraction Spiral"
  "Felix Klein & Caroline Series" "1895 / 1985"
  "C_n = ∏ [[a_k, 1], [1, 0]] ∈ GL(2, ℤ)\n|p_n q_{n-1} - p_{n-1} q_n| = 1"
  "Felix Klein (1895) interpreted continued-fraction convergents as upper and lower convex 'sails' on ℤ² straddling y = αx; Caroline Series (1985) dualized them into hyperbolic Farey cutting geodesics on ℍ²."

meta32-LameSuperellipse : SpiralExhibitMeta
meta32-LameSuperellipse = mkMeta "32" "32-lame-superellipse-spiral" "Vol. VIII · Arithmetic Horizons"
  "Lamé's Theorem & the Lᵖ Superellipse Spiral"
  "Gabriel Lamé" "1818 / 1844"
  "euclid(a, b) = n\n⇒  a ≥ F_{n+2} ,  b ≥ F_{n+1}\n|x/a|ᵖ + |y/b|ᵖ = 1"
  "Unites Gabriel Lamé's two immortal gems: his 1818 family of Lᵖ superellipses interpolating astroids, diamonds, ellipses, and squircles, and his 1844 complexity theorem proving Fibonacci pairs maximize Euclidean divisions."

meta33-PadicSolenoid : SpiralExhibitMeta
meta33-PadicSolenoid = mkMeta "33" "33-padic-solenoid" "Vol. VIII · Non-Archimedean"
  "The p-adic Solenoid & Ultrametric Spiral"
  "Kurt Hensel, Leopold Vietoris & David van Dantzig" "1897 / 1927 / 1930"
  "Σ_p = lim_← (ℝ / pⁿℤ)\n|x + y|_p ≤ max(|x|_p, |y|_p)"
  "Hensel (1897) invented p-adic numbers where every triangle is isosceles; Vietoris (1927) and van Dantzig (1930) built the p-adic solenoid Σ_p—a compact connected space of unclosed nested torus threads without path-connectivity."
