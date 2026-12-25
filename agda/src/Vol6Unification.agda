{-# OPTIONS --safe --without-K #-}

-- | Volume VI: Grand Unification & Dualities of Mathematical Spirals.
--   Theoretical Backbone: Felix Klein's Erlangen Program (1872) x Sophus Lie's One-Parameter
--   Subgroups (1870s) x Harmonic Analysis on Locally Compact Groups (von Neumann-Schoenberg 1941),
--   with historical horizon toward GL_1 characters and Ulam's quadratic L-functions.

module Vol6Unification where

open import Core.Prelude
open import Vol1Planar
open import Vol2Space
open import Vol3HigherDim
open import Vol4InfiniteDim
open import Vol5GodelCTC
open import Vol7BeyondErlangen
open import Vol8ArithmeticHorizons
open import Vol8Metamathematics
open import Vol9LanglandsSanctuary

-- ============================================================================
-- Theorem Set I & II & III over Any TrigHypSpace
-- ============================================================================

module GrandUnification (S : TrigHypSpace) where
  open TrigHypSpace S
  open PlanarTheory S
  open SpaceTheory S

  -- --------------------------------------------------------------------------
  -- Theorem Set I: Steiner-Magnus-Bellavitis Circle Inversion Duality (r ↦ 1/r)
  -- --------------------------------------------------------------------------

  circleInvert : Carrier → Carrier
  circleInvert r = invR r

  -- Involution: inverting twice restores any spiral radius identically.
  inversion-involution : ∀ r → circleInvert (circleInvert r) ≡ r
  inversion-involution = inv-invol

  -- Duality 1: Circle inversion maps the pure Archimedean spiral r = a·θ
  -- directly onto the Hyperbolic spiral r = (1/a) / θ!
  archimedean-hyperbolic-duality : ∀ a θ →
    circleInvert (archimedeanR 0# a θ) ≡ hyperbolicR (invR a) θ
  archimedean-hyperbolic-duality a θ =
    begin
      invR (0# +# (a *# θ)) ≡⟨ cong invR (+-zeroˡ (a *# θ)) ⟩
      invR (a *# θ)         ≡⟨ inv-mul a θ ⟩
      invR a *# invR θ      ∎

  -- Duality 2: Circle inversion maps Fermat's squared radius r^2 = a^2·θ
  -- directly onto the Lituus squared radius r^2 = (1/a)^2 / θ!
  fermat-lituus-duality : ∀ a θ →
    circleInvert (fermatRadSq a θ) ≡ lituusRadSq (invR a) θ
  fermat-lituus-duality a θ =
    begin
      invR ((a *# a) *# θ)          ≡⟨ inv-mul (a *# a) θ ⟩
      invR (a *# a) *# invR θ       ≡⟨ cong (λ w → w *# invR θ) (inv-mul a a) ⟩
      (invR a *# invR a) *# invR θ  ∎

  -- Duality 3 (Jacob Bernoulli's "Eadem mutata resurgo", 1692):
  -- Circle inversion maps the Logarithmic Spiral a·exp(bθ) onto another
  -- Logarithmic Spiral (1/a)·exp(-(bθ)) of oppositechirality!
  logarithmic-self-duality : ∀ a b θ →
    circleInvert (logarithmicR a b θ) ≡ invR a *# expR (- (b *# θ))
  logarithmic-self-duality a b θ =
    begin
      invR (a *# expR (b *# θ))        ≡⟨ inv-mul a (expR (b *# θ)) ⟩
      invR a *# invR (expR (b *# θ))   ≡⟨ cong (λ w → invR a *# w) (inv-exp (b *# θ)) ⟩
      invR a *# expR (- (b *# θ))      ∎

  -- --------------------------------------------------------------------------
  -- Theorem Set II: Edmond Halley's Stereographic Bridge (1696)
  --   3D Spherical Loxodrome  ──(North-Pole Stereographic Projection)──▶  2D Logarithmic Spiral
  -- --------------------------------------------------------------------------

  stereographicNorth : Point3D → Point2D
  stereographicNorth (x , (y , z)) =
    let scale = invR (1# -# z) in
    (x *# scale , y *# scale)

  -- Theorem (Halley 1696): Projecting the 3D Spherical Loxodrome from the north pole
  -- onto the equatorial plane yields the exact 2D Logarithmic Spiral r(θ) = exp(kθ)!
  halley-stereographic-loxodrome-bridge : ∀ k θ →
    stereographicNorth (sphericalLoxodrome k θ)
      ≡ polarToCart (logarithmicR 1# k θ) θ
  halley-stereographic-loxodrome-bridge k θ =
    let u     = k *# θ
        scale = invR (1# -# tanhR u)
    in cong₂ _,_ (coord-eq (cosR θ)) (coord-eq (sinR θ))
    where
      u     = k *# θ
      scale = invR (1# -# tanhR u)

      coord-eq : ∀ trig → (sechR u *# trig) *# scale ≡ (1# *# expR u) *# trig
      coord-eq trig =
        begin
          (sechR u *# trig) *# scale
            ≡⟨ *-assoc (sechR u) trig scale ⟩
          sechR u *# (trig *# scale)
            ≡⟨ cong (λ w → sechR u *# w) (*-comm trig scale) ⟩
          sechR u *# (scale *# trig)
            ≡⟨ sym (*-assoc (sechR u) scale trig) ⟩
          (sechR u *# scale) *# trig
            ≡⟨ cong (λ w → w *# trig) (halley-bridge u) ⟩
          expR u *# trig
            ≡⟨ cong (λ w → w *# trig) (sym (*-oneˡ (expR u))) ⟩
          (1# *# expR u) *# trig ∎

  -- --------------------------------------------------------------------------
  -- Theorem Set III: Ernesto Cesaro's Intrinsic Curvature Spectrum (1896)
  --   κ(s) = a · s^m  for  m ∈ { 0 (Circle/Helix), +1 (Clothoid), -1 (Logarithmic) }
  -- --------------------------------------------------------------------------

  data CesaroExponent : Set where
    mZero   : CesaroExponent   -- m =  0 : κ(s) = a        (Circle & Circular Helix)
    mOne    : CesaroExponent   -- m = +1 : κ(s) = a · s    (Euler / Cornu Clothoid)
    mNegOne : CesaroExponent   -- m = -1 : κ(s) = a / s    (Logarithmic Spiral)

  cesaroCurvature : CesaroExponent → Carrier → Carrier → Carrier
  cesaroCurvature mZero   a _ = a
  cesaroCurvature mOne    a s = a *# s
  cesaroCurvature mNegOne a s = a *# invR s

  cesaro-m0-constant : ∀ a s₁ s₂ →
    cesaroCurvature mZero a s₁ ≡ cesaroCurvature mZero a s₂
  cesaro-m0-constant _ _ _ = refl

  cesaro-m1-is-clothoid : ∀ a s →
    cesaroCurvature mOne a s ≡ clothoidCurvature a s
  cesaro-m1-is-clothoid _ _ = refl

  cesaro-mNeg1-scale-invariant : ∀ a s → (invR s *# s ≡ 1#) →
    cesaroCurvature mNegOne a s *# s ≡ a
  cesaro-mNeg1-scale-invariant a s inv-law =
    begin
      (a *# invR s) *# s ≡⟨ *-assoc a (invR s) s ⟩
      a *# (invR s *# s) ≡⟨ cong (λ w → a *# w) inv-law ⟩
      a *# 1#            ≡⟨ *-oneʳ a ⟩
      a                  ∎

-- ============================================================================
-- Theorem Set IV: Erlangen-Lie One-Parameter Symmetry Orbit Unification
-- ============================================================================

record ErlangenGroupFlow (P : CommRing) (X : Set) : Set where
  open CommRing P
  field
    act     : Carrier → X → X
    act-zero : ∀ x → act 0# x ≡ x
    act-add  : ∀ t s x → act (t +# s) x ≡ act t (act s x)

  orbit : X → Carrier → X
  orbit x₀ t = act t x₀

  -- Universal Orbit Semigroup Theorem (unifying 2D Sim(2), 3D SE(3), R^{2k} SO(2k),
  -- Hilbert U(H), and Godel's Lorentzian Killing flow):
  orbit-group-law : ∀ x₀ t s → orbit x₀ (t +# s) ≡ act t (orbit x₀ s)
  orbit-group-law x₀ t s = act-add t s x₀

-- Concrete instantiation: 1D / Radial Multiplicative Similarity Flow (Logarithmic Spiral)
logSpiralErlangenFlow : (S : TrigHypSpace) → (b : TrigHypSpace.Carrier S) →
  ErlangenGroupFlow (TrigHypSpace.ring S) (TrigHypSpace.Carrier S)
logSpiralErlangenFlow S b = record
  { act      = λ t r → expR (b *# t) *# r
  ; act-zero = λ r →
      begin
        expR (b *# 0#) *# r ≡⟨ cong (λ w → expR w *# r) (*-zeroʳ b) ⟩
        expR 0# *# r        ≡⟨ cong (λ w → w *# r) exp-zero ⟩
        1# *# r             ≡⟨ *-oneˡ r ⟩
        r                   ∎
  ; act-add  = λ t s r →
      begin
        expR (b *# (t +# s)) *# r
          ≡⟨ cong (λ w → expR w *# r) (*-distribˡ-+ b t s) ⟩
        expR ((b *# t) +# (b *# s)) *# r
          ≡⟨ cong (λ w → w *# r) (exp-hom (b *# t) (b *# s)) ⟩
        (expR (b *# t) *# expR (b *# s)) *# r
          ≡⟨ *-assoc (expR (b *# t)) (expR (b *# s)) r ⟩
        expR (b *# t) *# (expR (b *# s) *# r) ∎
  }
  where open TrigHypSpace S

-- ============================================================================
-- Theorem Set V: Emmy Noether's Symmetry-Conservation Theorem (1918)
--   1. SO(2) Rotational Symmetry (x F_y - y F_x = 0)  ⟹  dJ_z/dt = 0
--   2. SE(3) Helical Screw Symmetry ((x F_y - y F_x) + h F_z = 0)
--      ⟹  Helical Momentum K_h = J_z + h P_z is Conserved!
-- ============================================================================

module NoetherHelicalConservation (S : TrigHypSpace) where
  open TrigHypSpace S
  open SpaceTheory S
  open RingExtras ring

  -- Planar / axial angular momentum J_z = m (x v_y - y v_x) and linear momentum P_z = m v_z
  angularMomentumZ : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
  angularMomentumZ m x y vx vy = m *# ((x *# vy) -# (y *# vx))

  linearMomentumZ : Carrier → Carrier → Carrier
  linearMomentumZ m vz = m *# vz

  -- Noether invariant conjugate to the 3D helical screw generator ξ_h = ∂_φ + h ∂_z
  helicalMomentum : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
  helicalMomentum m h x y vx vy vz =
    angularMomentumZ m x y vx vy +# (h *# linearMomentumZ m vz)

  -- Leibniz time derivative of (x v_y - y v_x) along (x', y') = (v_x, v_y), (v_x', v_y') = (a_x, a_y)
  leibnizCrossRate : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
  leibnizCrossRate x y vx vy ax ay =
    ((vx *# vy) +# (x *# ay)) -# ((vy *# vx) +# (y *# ax))

  -- Exact cancellation of the kinetic velocity cross-term v_x v_y - v_y v_x ≡ 0
  leibniz-kinetic-cancel : ∀ x y vx vy ax ay →
    leibnizCrossRate x y vx vy ax ay ≡ (x *# ay) -# (y *# ax)
  leibniz-kinetic-cancel x y vx vy ax ay =
    begin
      ((vx *# vy) +# (x *# ay)) -# ((vy *# vx) +# (y *# ax))
        ≡⟨ cong₂ _-#_ (+-comm (vx *# vy) (x *# ay))
                      (trans (cong (λ w → w +# (y *# ax)) (*-comm vy vx))
                             (+-comm (vx *# vy) (y *# ax))) ⟩
      ((x *# ay) +# (vx *# vy)) -# ((y *# ax) +# (vx *# vy))
        ≡⟨ sub-cancel-offsetʳ (x *# ay) (y *# ax) (vx *# vy) ⟩
      (x *# ay) -# (y *# ax) ∎

  angularMomentumRate : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
  angularMomentumRate m x y vx vy ax ay = m *# leibnizCrossRate x y vx vy ax ay

  helicalMomentumRate : Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier → Carrier
  helicalMomentumRate m h x y vx vy ax ay az =
    angularMomentumRate m x y vx vy ax ay +# (h *# (m *# az))

  -- Torque balance under Euler-Lagrange / Newton equations (m a_x = F_x, m a_y = F_y):
  noether-torque-law : ∀ m x y vx vy ax ay Fx Fy →
    (m *# ax ≡ Fx) → (m *# ay ≡ Fy) →
    angularMomentumRate m x y vx vy ax ay ≡ (x *# Fy) -# (y *# Fx)
  noether-torque-law m x y vx vy ax ay Fx Fy hFx hFy =
    begin
      m *# leibnizCrossRate x y vx vy ax ay
        ≡⟨ cong (λ w → m *# w) (leibniz-kinetic-cancel x y vx vy ax ay) ⟩
      m *# ((x *# ay) -# (y *# ax))
        ≡⟨ sym (mul-sub-distribˡ m (x *# ay) (y *# ax)) ⟩
      (m *# (x *# ay)) -# (m *# (y *# ax))
        ≡⟨ cong₂ _-#_ (swap-mul m x ay) (swap-mul m y ax) ⟩
      (x *# (m *# ay)) -# (y *# (m *# ax))
        ≡⟨ cong₂ _-#_ (cong (λ w → x *# w) hFy) (cong (λ w → y *# w) hFx) ⟩
      (x *# Fy) -# (y *# Fx) ∎
    where
      swap-mul : ∀ a b c → a *# (b *# c) ≡ b *# (a *# c)
      swap-mul a b c =
        begin
          a *# (b *# c) ≡⟨ sym (*-assoc a b c) ⟩
          (a *# b) *# c ≡⟨ cong (λ w → w *# c) (*-comm a b) ⟩
          (b *# a) *# c ≡⟨ *-assoc b a c ⟩
          b *# (a *# c) ∎

  -- Theorem V.1 (Noether Rotational Conservation):
  -- Rotational SO(2) symmetry (vanishing torque x F_y - y F_x ≡ 0) implies dJ_z/dt ≡ 0.
  noether-rotational-conservation : ∀ m x y vx vy ax ay Fx Fy →
    (m *# ax ≡ Fx) → (m *# ay ≡ Fy) →
    ((x *# Fy) -# (y *# Fx) ≡ 0#) →
    angularMomentumRate m x y vx vy ax ay ≡ 0#
  noether-rotational-conservation m x y vx vy ax ay Fx Fy hFx hFy hRot =
    trans (noether-torque-law m x y vx vy ax ay Fx Fy hFx hFy) hRot

  -- Theorem V.2 (Noether 3D Helical Screw Conservation):
  -- In a screw-symmetric field invariant under (φ ↦ φ + ε, z ↦ z + hε) so that neither J_z nor P_z
  -- need be conserved alone, the directional symmetry identity (x F_y - y F_x) + h F_z ≡ 0
  -- forces exact conservation of helical momentum d(J_z + h P_z)/dt ≡ 0!
  noether-helical-conservation : ∀ m h x y vx vy ax ay az Fx Fy Fz →
    (m *# ax ≡ Fx) → (m *# ay ≡ Fy) → (m *# az ≡ Fz) →
    (((x *# Fy) -# (y *# Fx)) +# (h *# Fz) ≡ 0#) →
    helicalMomentumRate m h x y vx vy ax ay az ≡ 0#
  noether-helical-conservation m h x y vx vy ax ay az Fx Fy Fz hFx hFy hFz hScrew =
    begin
      angularMomentumRate m x y vx vy ax ay +# (h *# (m *# az))
        ≡⟨ cong₂ _+#_ (noether-torque-law m x y vx vy ax ay Fx Fy hFx hFy)
                      (cong (λ w → h *# w) hFz) ⟩
      ((x *# Fy) -# (y *# Fx)) +# (h *# Fz)
        ≡⟨ hScrew ⟩
      0# ∎

  -- Theorem V.3 (Explicit Helical Momentum of the Circular Helix):
  -- Evaluating K_h = J_z + h P_z along γ(t) = (R cos t, R sin t, h t) yields the time-independent
  -- constant of motion m (R² + h²).
  noether-circular-helix-value : ∀ m R h t →
    let (x , (y , _))    = circularHelix R h t
        (vx , (vy , vz)) = circularHelixVelocity R h t
    in helicalMomentum m h x y vx vy vz ≡ m *# (sq R +# sq h)
  noether-circular-helix-value m R h t =
    begin
      (m *# (((R *# cosR t) *# (R *# cosR t)) -# ((R *# sinR t) *# (- (R *# sinR t)))))
      +# (h *# (m *# h))
        ≡⟨ cong₂ _+#_
             (cong (λ w → m *# w)
               (begin
                 sq (R *# cosR t) -# ((R *# sinR t) *# (- (R *# sinR t)))
                   ≡⟨ cong (λ w → sq (R *# cosR t) -# w) (neg-mulʳ (R *# sinR t) (R *# sinR t)) ⟩
                 sq (R *# cosR t) -# (- sq (R *# sinR t))
                   ≡⟨ sub-neg-eq-add (sq (R *# cosR t)) (sq (R *# sinR t)) ⟩
                 sq (R *# cosR t) +# sq (R *# sinR t)
                   ≡⟨ polar-norm-sq R t ⟩
                 sq R ∎))
             (begin
               h *# (m *# h) ≡⟨ *-comm h (m *# h) ⟩
               (m *# h) *# h ≡⟨ *-assoc m h h ⟩
               m *# sq h     ∎) ⟩
      (m *# sq R) +# (m *# sq h)
        ≡⟨ sym (*-distribˡ-+ m (sq R) (sq h)) ⟩
      m *# (sq R +# sq h) ∎

-- ============================================================================
-- Theorem Set VI: Poincare-Thurston Topological Boundary & Non-Abelian Nil Helices
--   (Henri Poincare 1895, Werner Heisenberg / Hermann Weyl 1927, William Thurston 1982)
-- ============================================================================

module ThurstonNilGeometry (R : CommRing) where
  open CommRing R

  -- Elements (x, y, z) of Thurston's 3-dimensional Nil (Heisenberg) geometry group
  NilPoint : Set
  NilPoint = Carrier × (Carrier × Carrier)

  mkNil : Carrier → Carrier → Carrier → NilPoint
  mkNil x y z = (x , (y , z))

  nilId : NilPoint
  nilId = mkNil 0# 0# 0#

  -- Twisted non-abelian spiral multiplication:
  -- (x₁, y₁, z₁) ⋆ (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + x₁ · y₂)
  nilMul : NilPoint → NilPoint → NilPoint
  nilMul (x₁ , (y₁ , z₁)) (x₂ , (y₂ , z₂)) =
    mkNil (x₁ +# x₂) (y₁ +# y₂) ((z₁ +# z₂) +# (x₁ *# y₂))

  -- Twisted group inverse (-x, -y, -z + x · y)
  nilInv : NilPoint → NilPoint
  nilInv (x , (y , z)) = mkNil (- x) (- y) ((- z) +# (x *# y))

  nil-id-left : ∀ g → nilMul nilId g ≡ g
  nil-id-left (x , (y , z)) =
    cong₂ _,_ (+-zeroˡ x)
      (cong₂ _,_ (+-zeroˡ y)
        (begin
          (0# +# z) +# (0# *# y) ≡⟨ cong₂ _+#_ (+-zeroˡ z) (*-zeroˡ y) ⟩
          z +# 0#                ≡⟨ +-zeroʳ z ⟩
          z                      ∎))

  nil-id-right : ∀ g → nilMul g nilId ≡ g
  nil-id-right (x , (y , z)) =
    cong₂ _,_ (+-zeroʳ x)
      (cong₂ _,_ (+-zeroʳ y)
        (begin
          (z +# 0#) +# (x *# 0#) ≡⟨ cong₂ _+#_ (+-zeroʳ z) (*-zeroʳ x) ⟩
          z +# 0#                ≡⟨ +-zeroʳ z ⟩
          z                      ∎))

  nil-assoc : ∀ a b c → nilMul (nilMul a b) c ≡ nilMul a (nilMul b c)
  nil-assoc (x₁ , (y₁ , z₁)) (x₂ , (y₂ , z₂)) (x₃ , (y₃ , z₃)) =
    cong₂ _,_ (+-assoc x₁ x₂ x₃)
      (cong₂ _,_ (+-assoc y₁ y₂ y₃) z-assoc)
    where
      P = x₁ *# y₂
      Q = x₁ *# y₃
      T = x₂ *# y₃

      z-assoc : (((z₁ +# z₂) +# P) +# z₃) +# ((x₁ +# x₂) *# y₃)
              ≡ (z₁ +# ((z₂ +# z₃) +# T)) +# (x₁ *# (y₂ +# y₃))
      z-assoc =
        begin
          (((z₁ +# z₂) +# P) +# z₃) +# ((x₁ +# x₂) *# y₃)
            ≡⟨ cong₂ _+#_
                 (begin
                   ((z₁ +# z₂) +# P) +# z₃ ≡⟨ +-assoc (z₁ +# z₂) P z₃ ⟩
                   (z₁ +# z₂) +# (P +# z₃) ≡⟨ cong (λ w → (z₁ +# z₂) +# w) (+-comm P z₃) ⟩
                   (z₁ +# z₂) +# (z₃ +# P) ≡⟨ sym (+-assoc (z₁ +# z₂) z₃ P) ⟩
                   ((z₁ +# z₂) +# z₃) +# P ∎)
                 (*-distribʳ-+ x₁ x₂ y₃) ⟩
          (((z₁ +# z₂) +# z₃) +# P) +# (Q +# T)
            ≡⟨ +-assoc ((z₁ +# z₂) +# z₃) P (Q +# T) ⟩
          ((z₁ +# z₂) +# z₃) +# (P +# (Q +# T))
            ≡⟨ cong₂ _+#_ (+-assoc z₁ z₂ z₃)
                 (begin
                   P +# (Q +# T) ≡⟨ cong (λ w → P +# w) (+-comm Q T) ⟩
                   P +# (T +# Q) ≡⟨ sym (+-assoc P T Q) ⟩
                   (P +# T) +# Q ≡⟨ cong (λ w → w +# Q) (+-comm P T) ⟩
                   (T +# P) +# Q ≡⟨ +-assoc T P Q ⟩
                   T +# (P +# Q) ∎) ⟩
          (z₁ +# (z₂ +# z₃)) +# (T +# (P +# Q))
            ≡⟨ sym (+-assoc (z₁ +# (z₂ +# z₃)) T (P +# Q)) ⟩
          ((z₁ +# (z₂ +# z₃)) +# T) +# (P +# Q)
            ≡⟨ cong₂ _+#_ (+-assoc z₁ (z₂ +# z₃) T) (sym (*-distribˡ-+ x₁ y₂ y₃)) ⟩
          (z₁ +# ((z₂ +# z₃) +# T)) +# (x₁ *# (y₂ +# y₃)) ∎

  nil-inv-left : ∀ g → nilMul (nilInv g) g ≡ nilId
  nil-inv-left (x , (y , z)) =
    cong₂ _,_ (+-invˡ x)
      (cong₂ _,_ (+-invˡ y)
        (begin
          (((- z) +# (x *# y)) +# z) +# ((- x) *# y)
            ≡⟨ cong₂ _+#_
                 (begin
                   ((- z) +# (x *# y)) +# z ≡⟨ +-assoc (- z) (x *# y) z ⟩
                   (- z) +# ((x *# y) +# z) ≡⟨ cong (λ w → (- z) +# w) (+-comm (x *# y) z) ⟩
                   (- z) +# (z +# (x *# y)) ≡⟨ sym (+-assoc (- z) z (x *# y)) ⟩
                   ((- z) +# z) +# (x *# y) ≡⟨ cong (λ w → w +# (x *# y)) (+-invˡ z) ⟩
                   0# +# (x *# y)           ≡⟨ +-zeroˡ (x *# y) ⟩
                   x *# y                   ∎)
                 (neg-mulˡ x y) ⟩
          (x *# y) +# (- (x *# y))
            ≡⟨ +-invʳ (x *# y) ⟩
          0# ∎))

  nil-inv-right : ∀ g → nilMul g (nilInv g) ≡ nilId
  nil-inv-right (x , (y , z)) =
    cong₂ _,_ (+-invʳ x)
      (cong₂ _,_ (+-invʳ y)
        (begin
          (z +# ((- z) +# (x *# y))) +# (x *# (- y))
            ≡⟨ cong₂ _+#_
                 (begin
                   z +# ((- z) +# (x *# y)) ≡⟨ sym (+-assoc z (- z) (x *# y)) ⟩
                   (z +# (- z)) +# (x *# y) ≡⟨ cong (λ w → w +# (x *# y)) (+-invʳ z) ⟩
                   0# +# (x *# y)           ≡⟨ +-zeroˡ (x *# y) ⟩
                   x *# y                   ∎)
                 (neg-mulʳ x y) ⟩
          (x *# y) +# (- (x *# y))
            ≡⟨ +-invʳ (x *# y) ⟩
          0# ∎))

  -- Horizontal generators X(u) = (u, 0, 0), Y(v) = (0, v, 0), and central fiber Z(w) = (0, 0, w)
  nilX : Carrier → NilPoint
  nilX u = mkNil u 0# 0#

  nilY : Carrier → NilPoint
  nilY v = mkNil 0# v 0#

  nilZ : Carrier → NilPoint
  nilZ w = mkNil 0# 0# w

  nilComm : NilPoint → NilPoint → NilPoint
  nilComm a b = nilMul (nilMul (nilMul a b) (nilInv a)) (nilInv b)

  -- Theorem VI.1 (Non-Abelian Horizontal Skew & Central Helical Holonomy):
  -- Unlike Euclidean ℝ³ or the abelian torus T² where [X(u), Y(v)] = 0, traversing a closed
  -- horizontal rectangle X(u) · Y(v) · X(u)⁻¹ · Y(v)⁻¹ in Thurston's Nil geometry climbs
  -- vertically along the central fiber by pitch u · v!
  nil-horizontal-skew : ∀ u v →
    (nilMul (nilX u) (nilY v) ≡ mkNil u v (u *# v)) ×
    (nilMul (nilY v) (nilX u) ≡ mkNil u v 0#)
  nil-horizontal-skew u v =
    ( cong₂ _,_ (+-zeroʳ u)
        (cong₂ _,_ (+-zeroˡ v)
          (trans (cong (λ w → w +# (u *# v)) (+-zeroˡ 0#)) (+-zeroˡ (u *# v))))
    , cong₂ _,_ (+-zeroˡ u)
        (cong₂ _,_ (+-zeroʳ v)
          (trans (cong₂ _+#_ (+-zeroˡ 0#) (*-zeroˡ 0#)) (+-zeroˡ 0#))) )

  nil-commutator-helical-pitch : ∀ u v →
    nilComm (nilX u) (nilY v) ≡ nilZ (u *# v)
  nil-commutator-helical-pitch u v =
    let neg0 : - 0# ≡ 0#
        neg0 = sym (neg-unique 0# 0# (+-zeroˡ 0#))
        invX : nilInv (nilX u) ≡ mkNil (- u) 0# 0#
        invX = cong₂ _,_ refl
                 (cong₂ _,_ neg0
                   (trans (cong₂ _+#_ neg0 (*-zeroʳ u)) (+-zeroˡ 0#)))
        invY : nilInv (nilY v) ≡ mkNil 0# (- v) 0#
        invY = cong₂ _,_ neg0
                 (cong₂ _,_ refl
                   (trans (cong₂ _+#_ neg0 (*-zeroˡ v)) (+-zeroˡ 0#)))
        step1 : nilMul (nilX u) (nilY v) ≡ mkNil u v (u *# v)
        step1 = fst (nil-horizontal-skew u v)
        step2 : nilMul (mkNil u v (u *# v)) (mkNil (- u) 0# 0#) ≡ mkNil 0# v (u *# v)
        step2 = cong₂ _,_ (+-invʳ u)
                  (cong₂ _,_ (+-zeroʳ v)
                    (trans (cong₂ _+#_ (+-zeroʳ (u *# v)) (*-zeroʳ u)) (+-zeroʳ (u *# v))))
        step3 : nilMul (mkNil 0# v (u *# v)) (mkNil 0# (- v) 0#) ≡ nilZ (u *# v)
        step3 = cong₂ _,_ (+-zeroˡ 0#)
                  (cong₂ _,_ (+-invʳ v)
                    (trans (cong₂ _+#_ (+-zeroʳ (u *# v)) (*-zeroˡ (- v))) (+-zeroʳ (u *# v))))
    in
    begin
      nilMul (nilMul (nilMul (nilX u) (nilY v)) (nilInv (nilX u))) (nilInv (nilY v))
        ≡⟨ cong₂ nilMul (cong₂ nilMul step1 invX) invY ⟩
      nilMul (nilMul (mkNil u v (u *# v)) (mkNil (- u) 0# 0#)) (mkNil 0# (- v) 0#)
        ≡⟨ cong (λ w → nilMul w (mkNil 0# (- v) 0#)) step2 ⟩
      nilMul (mkNil 0# v (u *# v)) (mkNil 0# (- v) 0#)
        ≡⟨ step3 ⟩
      nilZ (u *# v) ∎

-- ============================================================================
-- Master Museum Catalog: All 30 Exhibits in Canonical Order (Vol. I – VII)
-- ============================================================================

all24ExhibitMetas : List SpiralExhibitMeta
all24ExhibitMetas =
  meta01-Archimedean ∷ meta02-Fermat     ∷ meta03-Hyperbolic ∷ meta04-Lituus    ∷
  meta05-Logarithmic ∷ meta06-Golden     ∷ meta07-Clothoid   ∷ meta08-Cotes     ∷
  meta09-Theodorus   ∷ meta10-Ulam       ∷ meta11-Smith      ∷ meta12-Helix     ∷
  meta13-Lancret     ∷ meta14-Loxodrome  ∷ meta15-Conical    ∷ meta16-TorusKnot ∷
  meta17-DNA         ∷ meta18-Superhelix ∷ meta19-LieMulti   ∷ meta20-Hopf      ∷
  meta21-Schoenberg  ∷ meta22-Brownian   ∷ meta23-Quantum    ∷ meta24-GodelCTC  ∷ []

all30ExhibitMetas : List SpiralExhibitMeta
all30ExhibitMetas =
  all24ExhibitMetas ++
  ( meta25-RiemannZeta ∷ meta26-Curlicue   ∷ meta27-Sacks ∷
    meta28-LimitCycle  ∷ meta29-Kerr       ∷ meta30-Beltrami ∷ [] )

all33ExhibitMetas : List SpiralExhibitMeta
all33ExhibitMetas =
  all30ExhibitMetas ++
  ( meta31-KleinSails ∷ meta32-LameSuperellipse ∷ meta33-PadicSolenoid ∷ [] )

all36ExhibitMetas : List SpiralExhibitMeta
all36ExhibitMetas =
  all33ExhibitMetas ++
  ( meta34-SierpinskiArrowhead ∷ meta35-SuslinTree ∷ meta36-GodelLawvere ∷ [] )

all40ExhibitMetas : List SpiralExhibitMeta
all40ExhibitMetas =
  all36ExhibitMetas ++
  ( meta37-TaylorSpiral ∷ meta38-DirichletEngine ∷
    meta39-BSDElliptic  ∷ meta40-LanglandsUnification ∷ [] )

metaV-Noether : SpiralExhibitMeta
metaV-Noether = mkMeta "V" "vol6-thm5-noether-helical" "Vol. VI · Theorem Set"
  "Emmy Noether's Helical Symmetry & Conservation"
  "Amalie Emmy Noether" "1918"
  "ξ_h = ∂_φ + h ∂_z\n⇒  d(J_z + h P_z) / dt = 0"
  "Proved in Emmy Noether's 1918 Göttingen paper 'Invariante Variationsprobleme': invariance under 3D screw shifts (φ ↦ φ+ε, z ↦ z+hε) locks helical momentum K_h = J_z + h P_z into an exact constant of motion."

metaVI-ThurstonNil : SpiralExhibitMeta
metaVI-ThurstonNil = mkMeta "VI" "vol6-thm6-thurston-nil" "Vol. VI · Theorem Set"
  "Poincaré–Thurston Nil Geometry & Helical Holonomy"
  "Henri Poincaré, Werner Heisenberg & William Thurston" "1895 / 1927 / 1982"
  "[X(u), Y(v)]_Nil = X · Y · X⁻¹ · Y⁻¹\n  = Z(u · v)"
  "In William Thurston's Nil 3-manifold geometry, horizontal translations fail to commute: traversing a closed base rectangle of area u·v lifts the endpoint vertically by Z(u·v) up a non-abelian helical staircase."
