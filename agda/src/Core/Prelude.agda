{-# OPTIONS --safe --without-K #-}

-- | Constructive Foundation & Algebraic Structures for the Encyclopedia of Mathematical Spirals.
--   Built directly on Agda 2.8 builtins with zero external dependencies and --safe verification.

module Core.Prelude where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Bool public using (Bool; true; false)
open import Agda.Builtin.Nat public using (Nat; zero; suc; _+_; _*_; _-_; _==_; _<_)
open import Agda.Builtin.List public using (List; []; _∷_)
open import Agda.Builtin.String public using (String; primStringAppend)
open import Agda.Builtin.Equality public using (_≡_; refl)

-- ============================================================================
-- 1. Propositional Equality & Equational Reasoning
-- ============================================================================

infix  1 begin_
infixr 2 _≡⟨_⟩_ _≡⟨⟩_
infix  3 _∎

sym : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {ℓ} {A : Set ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : Set ℓ₂} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {ℓ₁ ℓ₂ ℓ₃} {A : Set ℓ₁} {B : Set ℓ₂} {C : Set ℓ₃}
        (f : A → B → C) {x₁ x₂ : A} {y₁ y₂ : B} → x₁ ≡ x₂ → y₁ ≡ y₂ → f x₁ y₁ ≡ f x₂ y₂
cong₂ f refl refl = refl

subst : ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} (P : A → Set ℓ₂) {x y : A} → x ≡ y → P x → P y
subst P refl px = px

begin_ : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → x ≡ y
begin p = p

_≡⟨_⟩_ : ∀ {ℓ} {A : Set ℓ} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
_ ≡⟨ p ⟩ q = trans p q

_≡⟨⟩_ : ∀ {ℓ} {A : Set ℓ} (x : A) {y : A} → x ≡ y → x ≡ y
_ ≡⟨⟩ q = q

_∎ : ∀ {ℓ} {A : Set ℓ} (x : A) → x ≡ x
_ ∎ = refl

-- ============================================================================
-- 2. Products, Lists, Booleans, Strings, and Natural Arithmetic
-- ============================================================================

infixr 4 _,_
infixr 2 _×_
infixr 5 _++_
infixr 6 _++s_

record Σ {ℓ₁ ℓ₂} (A : Set ℓ₁) (B : A → Set ℓ₂) : Set (ℓ₁ ⊔ ℓ₂) where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ public

_×_ : ∀ {ℓ₁ ℓ₂} (A : Set ℓ₁) (B : Set ℓ₂) → Set (ℓ₁ ⊔ ℓ₂)
A × B = Σ A (λ _ → B)

if_then_else_ : ∀ {ℓ} {A : Set ℓ} → Bool → A → A → A
if true  then t else _ = t
if false then _ else f = f

not : Bool → Bool
not true  = false
not false = true

_&&_ : Bool → Bool → Bool
true  && b = b
false && _ = false

_||_ : Bool → Bool → Bool
true  || _ = true
false || b = b

_++_ : ∀ {ℓ} {A : Set ℓ} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

mapList : ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : Set ℓ₂} → (A → B) → List A → List B
mapList _ []       = []
mapList f (x ∷ xs) = f x ∷ mapList f xs

_++s_ : String → String → String
_++s_ = primStringAppend

concatStr : List String → String
concatStr []       = ""
concatStr (s ∷ ss) = s ++s concatStr ss

intercalateStr : String → List String → String
intercalateStr _   []           = ""
intercalateStr _   (s ∷ [])     = s
intercalateStr sep (s ∷ y ∷ ss) = s ++s sep ++s intercalateStr sep (y ∷ ss)

+-zeroʳ-Nat : (n : Nat) → n + 0 ≡ n
+-zeroʳ-Nat zero    = refl
+-zeroʳ-Nat (suc n) = cong suc (+-zeroʳ-Nat n)

+-sucʳ-Nat : (m n : Nat) → m + suc n ≡ suc (m + n)
+-sucʳ-Nat zero    n = refl
+-sucʳ-Nat (suc m) n = cong suc (+-sucʳ-Nat m n)

+-comm-Nat : (m n : Nat) → m + n ≡ n + m
+-comm-Nat zero    n = sym (+-zeroʳ-Nat n)
+-comm-Nat (suc m) n =
  begin
    suc (m + n) ≡⟨ cong suc (+-comm-Nat m n) ⟩
    suc (n + m) ≡⟨ sym (+-sucʳ-Nat n m) ⟩
    n + suc m   ∎

-- ============================================================================
-- 3. Museum Exhibit Metadata Record (Shared by Formal Catalog & SVG Engine)
-- ============================================================================

record SpiralExhibitMeta : Set where
  constructor mkMeta
  field
    exhibitNo      : String   -- "01" .. "24"
    slug           : String   -- Filename stem e.g. "01-archimedean"
    volume         : String   -- "Vol. I" .. "Vol. V"
    title          : String   -- Canonical English title
    discoverers    : String   -- Mathematician(s)
    year           : String   -- Historical date
    formulaDisplay : String   -- Concise formula for SVG museum plaque
    historicalNote : String   -- English discovery footnote

-- ============================================================================
-- 4. Constructive Commutative Ring & Derived Algebraic Identities
-- ============================================================================

record CommRing : Set₁ where
  infixl 6 _+#_ _-#_
  infixl 7 _*#_
  infix  8 -_
  field
    Carrier      : Set
    0#           : Carrier
    1#           : Carrier
    _+#_         : Carrier → Carrier → Carrier
    _*#_         : Carrier → Carrier → Carrier
    -_           : Carrier → Carrier
    _-#_         : Carrier → Carrier → Carrier
    +-assoc      : ∀ x y z → (x +# y) +# z ≡ x +# (y +# z)
    +-comm       : ∀ x y → x +# y ≡ y +# x
    +-zeroˡ      : ∀ x → 0# +# x ≡ x
    +-invʳ       : ∀ x → x +# (- x) ≡ 0#
    *-assoc      : ∀ x y z → (x *# y) *# z ≡ x *# (y *# z)
    *-comm       : ∀ x y → x *# y ≡ y *# x
    *-oneˡ       : ∀ x → 1# *# x ≡ x
    *-distribˡ-+ : ∀ x y z → x *# (y +# z) ≡ (x *# y) +# (x *# z)
    sub-def      : ∀ x y → x -# y ≡ x +# (- y)

  2# : Carrier
  2# = 1# +# 1#

  4# : Carrier
  4# = 2# +# 2#

  sq : Carrier → Carrier
  sq x = x *# x

  +-zeroʳ : ∀ x → x +# 0# ≡ x
  +-zeroʳ x = trans (+-comm x 0#) (+-zeroˡ x)

  +-invˡ : ∀ x → (- x) +# x ≡ 0#
  +-invˡ x = trans (+-comm (- x) x) (+-invʳ x)

  *-oneʳ : ∀ x → x *# 1# ≡ x
  *-oneʳ x = trans (*-comm x 1#) (*-oneˡ x)

  *-distribʳ-+ : ∀ x y z → (x +# y) *# z ≡ (x *# z) +# (y *# z)
  *-distribʳ-+ x y z =
    begin
      (x +# y) *# z         ≡⟨ *-comm (x +# y) z ⟩
      z *# (x +# y)         ≡⟨ *-distribˡ-+ z x y ⟩
      (z *# x) +# (z *# y)  ≡⟨ cong₂ _+#_ (*-comm z x) (*-comm z y) ⟩
      (x *# z) +# (y *# z)  ∎

  add-cancelˡ : ∀ a x y → a +# x ≡ a +# y → x ≡ y
  add-cancelˡ a x y eq =
    begin
      x                 ≡⟨ sym (+-zeroˡ x) ⟩
      0# +# x           ≡⟨ cong (λ u → u +# x) (sym (+-invˡ a)) ⟩
      ((- a) +# a) +# x ≡⟨ +-assoc (- a) a x ⟩
      (- a) +# (a +# x) ≡⟨ cong (λ u → (- a) +# u) eq ⟩
      (- a) +# (a +# y) ≡⟨ sym (+-assoc (- a) a y) ⟩
      ((- a) +# a) +# y ≡⟨ cong (λ u → u +# y) (+-invˡ a) ⟩
      0# +# y           ≡⟨ +-zeroˡ y ⟩
      y                 ∎

  *-zeroʳ : ∀ x → x *# 0# ≡ 0#
  *-zeroʳ x = add-cancelˡ (x *# 0#) (x *# 0#) 0#
    (begin
      (x *# 0#) +# (x *# 0#) ≡⟨ sym (*-distribˡ-+ x 0# 0#) ⟩
      x *# (0# +# 0#)        ≡⟨ cong (λ u → x *# u) (+-zeroˡ 0#) ⟩
      x *# 0#                ≡⟨ sym (+-zeroʳ (x *# 0#)) ⟩
      (x *# 0#) +# 0#        ∎)

  *-zeroˡ : ∀ x → 0# *# x ≡ 0#
  *-zeroˡ x = trans (*-comm 0# x) (*-zeroʳ x)

  neg-unique : ∀ x y → x +# y ≡ 0# → y ≡ - x
  neg-unique x y eq = add-cancelˡ x y (- x) (trans eq (sym (+-invʳ x)))

  neg-invol : ∀ x → - (- x) ≡ x
  neg-invol x = sym (neg-unique (- x) x (+-invˡ x))

  neg-mulʳ : ∀ x y → x *# (- y) ≡ - (x *# y)
  neg-mulʳ x y = neg-unique (x *# y) (x *# (- y))
    (begin
      (x *# y) +# (x *# (- y)) ≡⟨ sym (*-distribˡ-+ x y (- y)) ⟩
      x *# (y +# (- y))        ≡⟨ cong (λ u → x *# u) (+-invʳ y) ⟩
      x *# 0#                  ≡⟨ *-zeroʳ x ⟩
      0#                       ∎)

  neg-mulˡ : ∀ x y → (- x) *# y ≡ - (x *# y)
  neg-mulˡ x y =
    begin
      (- x) *# y ≡⟨ *-comm (- x) y ⟩
      y *# (- x) ≡⟨ neg-mulʳ y x ⟩
      - (y *# x) ≡⟨ cong -_ (*-comm y x) ⟩
      - (x *# y) ∎

  neg-sq : ∀ x → sq (- x) ≡ sq x
  neg-sq x =
    begin
      (- x) *# (- x) ≡⟨ neg-mulˡ x (- x) ⟩
      - (x *# (- x)) ≡⟨ cong -_ (neg-mulʳ x x) ⟩
      - (- (x *# x)) ≡⟨ neg-invol (x *# x) ⟩
      x *# x         ∎

  neg-add : ∀ x y → - (x +# y) ≡ (- x) +# (- y)
  neg-add x y = sym (neg-unique (x +# y) ((- x) +# (- y))
    (begin
      (x +# y) +# ((- x) +# (- y)) ≡⟨ +-assoc x y ((- x) +# (- y)) ⟩
      x +# (y +# ((- x) +# (- y))) ≡⟨ cong (λ u → x +# u) (sym (+-assoc y (- x) (- y))) ⟩
      x +# ((y +# (- x)) +# (- y)) ≡⟨ cong (λ u → x +# (u +# (- y))) (+-comm y (- x)) ⟩
      x +# (((- x) +# y) +# (- y)) ≡⟨ cong (λ u → x +# u) (+-assoc (- x) y (- y)) ⟩
      x +# ((- x) +# (y +# (- y))) ≡⟨ cong (λ u → x +# ((- x) +# u)) (+-invʳ y) ⟩
      x +# ((- x) +# 0#)           ≡⟨ cong (λ u → x +# u) (+-zeroʳ (- x)) ⟩
      x +# (- x)                   ≡⟨ +-invʳ x ⟩
      0#                           ∎))

  -- Cancellation lemma: (u + d) - u = d
  add-sub-cancelˡ : ∀ u d → (u +# d) -# u ≡ d
  add-sub-cancelˡ u d =
    begin
      (u +# d) -# u      ≡⟨ sub-def (u +# d) u ⟩
      (u +# d) +# (- u)  ≡⟨ cong (λ w → w +# (- u)) (+-comm u d) ⟩
      (d +# u) +# (- u)  ≡⟨ +-assoc d u (- u) ⟩
      d +# (u +# (- u))  ≡⟨ cong (λ w → d +# w) (+-invʳ u) ⟩
      d +# 0#            ≡⟨ +-zeroʳ d ⟩
      d                  ∎

  sub-self : ∀ x → x -# x ≡ 0#
  sub-self x = trans (sub-def x x) (+-invʳ x)

  -- Adding the same offset c to both terms cancels under subtraction:
  -- (a + c) - (b + c) = a - b
  sub-cancel-offsetʳ : ∀ a b c → (a +# c) -# (b +# c) ≡ a -# b
  sub-cancel-offsetʳ a b c =
    begin
      (a +# c) -# (b +# c)          ≡⟨ sub-def (a +# c) (b +# c) ⟩
      (a +# c) +# (- (b +# c))      ≡⟨ cong (λ w → (a +# c) +# w) (neg-add b c) ⟩
      (a +# c) +# ((- b) +# (- c))  ≡⟨ cong (λ w → (a +# c) +# w) (+-comm (- b) (- c)) ⟩
      (a +# c) +# ((- c) +# (- b))  ≡⟨ +-assoc a c ((- c) +# (- b)) ⟩
      a +# (c +# ((- c) +# (- b)))  ≡⟨ cong (λ w → a +# w) (sym (+-assoc c (- c) (- b))) ⟩
      a +# ((c +# (- c)) +# (- b))  ≡⟨ cong (λ w → a +# (w +# (- b))) (+-invʳ c) ⟩
      a +# (0# +# (- b))            ≡⟨ cong (λ w → a +# w) (+-zeroˡ (- b)) ⟩
      a +# (- b)                    ≡⟨ sym (sub-def a b) ⟩
      a -# b                        ∎

  -- Difference of squares: (x + y) * (x - y) = x^2 - y^2
  diff-of-squares : ∀ x y → (x +# y) *# (x -# y) ≡ sq x -# sq y
  diff-of-squares x y =
    begin
      (x +# y) *# (x -# y)
        ≡⟨ cong (λ w → (x +# y) *# w) (sub-def x y) ⟩
      (x +# y) *# (x +# (- y))
        ≡⟨ *-distribʳ-+ x y (x +# (- y)) ⟩
      (x *# (x +# (- y))) +# (y *# (x +# (- y)))
        ≡⟨ cong₂ _+#_ (*-distribˡ-+ x x (- y)) (*-distribˡ-+ y x (- y)) ⟩
      ((sq x) +# (x *# (- y))) +# ((y *# x) +# (y *# (- y)))
        ≡⟨ cong₂ _+#_ (cong (λ w → (sq x) +# w) (neg-mulʳ x y))
                      (cong₂ _+#_ (*-comm y x) (neg-mulʳ y y)) ⟩
      ((sq x) +# (- (x *# y))) +# ((x *# y) +# (- (sq y)))
        ≡⟨ +-assoc (sq x) (- (x *# y)) ((x *# y) +# (- (sq y))) ⟩
      (sq x) +# ((- (x *# y)) +# ((x *# y) +# (- (sq y))))
        ≡⟨ cong (λ w → (sq x) +# w) (sym (+-assoc (- (x *# y)) (x *# y) (- (sq y)))) ⟩
      (sq x) +# (((- (x *# y)) +# (x *# y)) +# (- (sq y)))
        ≡⟨ cong (λ w → (sq x) +# (w +# (- (sq y)))) (+-invˡ (x *# y)) ⟩
      (sq x) +# (0# +# (- (sq y)))
        ≡⟨ cong (λ w → (sq x) +# w) (+-zeroˡ (- (sq y))) ⟩
      (sq x) +# (- (sq y))
        ≡⟨ sym (sub-def (sq x) (sq y)) ⟩
      sq x -# sq y ∎

-- ============================================================================
-- 5. Trigonometric, Exponential, Hyperbolic & Multiplicative-Inverse Space
-- ============================================================================

record TrigHypSpace : Set₁ where
  field
    ring : CommRing
  open CommRing ring public

  field
    π#       : Carrier
    sinR     : Carrier → Carrier
    cosR     : Carrier → Carrier
    expR     : Carrier → Carrier
    sinhR    : Carrier → Carrier
    coshR    : Carrier → Carrier
    tanhR    : Carrier → Carrier
    sechR    : Carrier → Carrier
    invR     : Carrier → Carrier

    -- Fundamental analytic & geometric identities
    pythagorean     : ∀ θ → (sq (cosR θ)) +# (sq (sinR θ)) ≡ 1#
    hyp-sech-tanh   : ∀ u → (sq (sechR u)) +# (sq (tanhR u)) ≡ 1#
    halley-bridge   : ∀ u → sechR u *# invR (1# -# tanhR u) ≡ expR u
    exp-hom         : ∀ x y → expR (x +# y) ≡ expR x *# expR y
    exp-zero        : expR 0# ≡ 1#
    cos-add         : ∀ α β → cosR (α +# β) ≡ (cosR α *# cosR β) -# (sinR α *# sinR β)
    sin-add         : ∀ α β → sinR (α +# β) ≡ (sinR α *# cosR β) +# (cosR α *# sinR β)
    inv-invol       : ∀ x → invR (invR x) ≡ x
    inv-mul         : ∀ x y → invR (x *# y) ≡ invR x *# invR y
    inv-exp         : ∀ x → invR (expR x) ≡ expR (- x)

  2π# : Carrier
  2π# = 2# *# π#

  -- Factoring constant radial multiplier out of cos^2 + sin^2 = 1:
  -- (r * cos θ)^2 + (r * sin θ)^2 = r^2
  polar-norm-sq : ∀ r θ → (sq (r *# cosR θ)) +# (sq (r *# sinR θ)) ≡ sq r
  polar-norm-sq r θ =
    begin
      ((r *# cosR θ) *# (r *# cosR θ)) +# ((r *# sinR θ) *# (r *# sinR θ))
        ≡⟨ cong₂ _+#_ (circle-term r (cosR θ)) (circle-term r (sinR θ)) ⟩
      (sq r *# sq (cosR θ)) +# (sq r *# sq (sinR θ))
        ≡⟨ sym (*-distribˡ-+ (sq r) (sq (cosR θ)) (sq (sinR θ))) ⟩
      sq r *# ((sq (cosR θ)) +# (sq (sinR θ)))
        ≡⟨ cong (λ u → sq r *# u) (pythagorean θ) ⟩
      sq r *# 1#
        ≡⟨ *-oneʳ (sq r) ⟩
      sq r ∎
    where
      circle-term : ∀ a c → (a *# c) *# (a *# c) ≡ sq a *# sq c
      circle-term a c =
        begin
          (a *# c) *# (a *# c) ≡⟨ *-assoc a c (a *# c) ⟩
          a *# (c *# (a *# c)) ≡⟨ cong (λ u → a *# u) (sym (*-assoc c a c)) ⟩
          a *# ((c *# a) *# c) ≡⟨ cong (λ u → a *# (u *# c)) (*-comm c a) ⟩
          a *# ((a *# c) *# c) ≡⟨ cong (λ u → a *# u) (*-assoc a c c) ⟩
          a *# (a *# (c *# c)) ≡⟨ sym (*-assoc a a (c *# c)) ⟩
          (a *# a) *# (c *# c) ∎
