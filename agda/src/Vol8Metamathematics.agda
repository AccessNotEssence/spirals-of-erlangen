{-# OPTIONS --safe --without-K #-}

-- | Volume VIII: Arithmetic, Non-Archimedean & Metamathematical Horizons (Batch 2: Exhibits 34 - 36).
--
--   * #34 : Édouard Lucas (1878) & Wacław Sierpiński (1915) —
--           Pascal's Triangle mod 2, Carry-Free Bitmasks & Single-Stroke Sierpiński Arrowhead L-System
--   * #35 : Mikhail Suslin (1920), Ronald Jensen (1968), Solovay & Tennenbaum (1971) —
--           Suslin Tree, Countable Chain Condition (ccc) & Constructive Separable → CCC Injection
--   * #36 : Georg Cantor (1878), Kurt Gödel (1931), F. William Lawvere (1969) & D. Hofstadter (1979) —
--           Cantor Pairing Bijection ℕ × ℕ ≃ ℕ, Lossless Gödel Tree Coding & Lawvere's Strange Loop

module Vol8Metamathematics where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Core.Prelude

data ⊥ : Set where

⊥-elim : ∀ {ℓ} {A : Set ℓ} → ⊥ → A
⊥-elim ()

-- ============================================================================
-- Exhibit 34: Sierpiński Arrowhead Curve & Pascal's Triangle mod 2
--   (Édouard Lucas 1878, Wacław Sierpiński 1915)
-- ============================================================================

-- GF(2) addition (XOR): 1 + 1 ≡ 0 (mod 2) annihilates interior Pascal cells
xorB : Bool → Bool → Bool
xorB false b = b
xorB true  b = not b

xorB-self : ∀ b → xorB b b ≡ false
xorB-self false = refl
xorB-self true  = refl

xorB-comm : ∀ a b → xorB a b ≡ xorB b a
xorB-comm false false = refl
xorB-comm false true  = refl
xorB-comm true  false = refl
xorB-comm true  true  = refl

xorB-assoc : ∀ a b c → xorB (xorB a b) c ≡ xorB a (xorB b c)
xorB-assoc false b     c = refl
xorB-assoc true  false c = refl
xorB-assoc true  true  false = refl
xorB-assoc true  true  true  = refl

-- Single-pass Pascal's Triangle mod 2 row transition
pascalPairsMod2 : Bool → List Bool → List Bool
pascalPairsMod2 _    []       = true ∷ []
pascalPairsMod2 prev (x ∷ xs) = xorB prev x ∷ pascalPairsMod2 x xs

pascalMod2Row : Nat → List Bool
pascalMod2Row zero    = true ∷ []
pascalMod2Row (suc n) = pascalPairsMod2 false (pascalMod2Row n)

-- Mersenne rows 2^m - 1 are solid all-ones; dyadic rows 2^m hollow out the Sierpiński void!
pascal-mod2-row3-solid : pascalMod2Row 3 ≡ true ∷ true ∷ true ∷ true ∷ []
pascal-mod2-row3-solid = refl

pascal-mod2-row4-void : pascalMod2Row 4 ≡ true ∷ false ∷ false ∷ false ∷ true ∷ []
pascal-mod2-row4-void = refl

pascal-mod2-row7-solid :
  pascalMod2Row 7 ≡ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
pascal-mod2-row7-solid = refl

pascal-mod2-row8-void :
  pascalMod2Row 8 ≡ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []
pascal-mod2-row8-void = refl

-- Structural binary parity & shift for Lucas carry-free bitmask checking (binom(n, k) mod 2)
mod2Bool : Nat → Bool
mod2Bool zero          = false
mod2Bool (suc zero)    = true
mod2Bool (suc (suc n)) = mod2Bool n

div2Nat : Nat → Nat
div2Nat zero          = zero
div2Nat (suc zero)    = zero
div2Nat (suc (suc n)) = suc (div2Nat n)

-- Lucas mod 2 carry-free bit-submask test: every 1-bit of k must be a 1-bit of n
lucasMod2BitSubmask : Nat → Nat → Nat → Bool
lucasMod2BitSubmask zero    _ _ = true
lucasMod2BitSubmask (suc f) k n =
  if mod2Bool k && not (mod2Bool n)
  then false
  else lucasMod2BitSubmask f (div2Nat k) (div2Nat n)

-- Single-stroke Sierpiński Arrowhead L-System alphabet (+60° / -60° hexagonal turns)
data ArrowSym : Set where
  symA  : ArrowSym
  symB  : ArrowSym
  turnL : ArrowSym   -- +60°
  turnR : ArrowSym   -- -60°

-- Linear-time O(3^n) constructor-direct L-system step (zero intermediate list _++_ overhead):
--   A → B - A - B
--   B → A + B + A
arrowStep : List ArrowSym → List ArrowSym
arrowStep []             = []
arrowStep (symA  ∷ rest) = symB ∷ turnR ∷ symA ∷ turnR ∷ symB ∷ arrowStep rest
arrowStep (symB  ∷ rest) = symA ∷ turnL ∷ symB ∷ turnL ∷ symA ∷ arrowStep rest
arrowStep (turnL ∷ rest) = turnL ∷ arrowStep rest
arrowStep (turnR ∷ rest) = turnR ∷ arrowStep rest

arrowheadWord : Nat → List ArrowSym
arrowheadWord zero    = symA ∷ []
arrowheadWord (suc n) = arrowStep (arrowheadWord n)

arrowSegCount : List ArrowSym → Nat
arrowSegCount []             = zero
arrowSegCount (symA  ∷ rest) = suc (arrowSegCount rest)
arrowSegCount (symB  ∷ rest) = suc (arrowSegCount rest)
arrowSegCount (turnL ∷ rest) = arrowSegCount rest
arrowSegCount (turnR ∷ rest) = arrowSegCount rest

tripleNat : Nat → Nat
tripleNat zero    = zero
tripleNat (suc k) = suc (suc (suc (tripleNat k)))

pow3Nat : Nat → Nat
pow3Nat zero    = 1
pow3Nat (suc n) = tripleNat (pow3Nat n)

-- Theorem 34.1: Every Sierpiński Arrowhead L-system rewrite triples the active stroke count.
arrowStep-triples-segments : ∀ w →
  arrowSegCount (arrowStep w) ≡ tripleNat (arrowSegCount w)
arrowStep-triples-segments []             = refl
arrowStep-triples-segments (symA  ∷ rest) =
  cong (λ m → suc (suc (suc m))) (arrowStep-triples-segments rest)
arrowStep-triples-segments (symB  ∷ rest) =
  cong (λ m → suc (suc (suc m))) (arrowStep-triples-segments rest)
arrowStep-triples-segments (turnL ∷ rest) = arrowStep-triples-segments rest
arrowStep-triples-segments (turnR ∷ rest) = arrowStep-triples-segments rest

-- Theorem 34.2: Generation n of the Sierpiński Arrowhead Curve consists of exactly 3^n strokes
-- at spatial scale 1 / 2^n (self-similarity ratio 3 = 2^(d_H), d_H = log₂ 3).
arrowhead-segCount-pow3 : ∀ n →
  arrowSegCount (arrowheadWord n) ≡ pow3Nat n
arrowhead-segCount-pow3 zero    = refl
arrowhead-segCount-pow3 (suc n) =
  trans (arrowStep-triples-segments (arrowheadWord n))
        (cong tripleNat (arrowhead-segCount-pow3 n))

-- ============================================================================
-- Exhibit 35: Suslin Tree & the Countable Chain Condition (ccc) Horizon
--   (Mikhail Suslin 1920, Ronald Jensen 1968, Solovay & Tennenbaum 1971)
-- ============================================================================

InjectiveMap : ∀ {ℓ₁ ℓ₂} {X : Set ℓ₁} {Y : Set ℓ₂} → (X → Y) → Set (ℓ₁ ⊔ ℓ₂)
InjectiveMap f = ∀ x₁ x₂ → f x₁ ≡ f x₂ → x₁ ≡ x₂

CountablyEmbeddable : ∀ {ℓ} → Set ℓ → Set ℓ
CountablyEmbeddable I = Σ (I → Nat) InjectiveMap

-- Pure type-theoretic specification (never postulated as an axiom!) of a Suslin Tree:
-- an uncountable tree poset (¬ CountablyEmbeddable T) in which every chain and every
-- antichain embeds injectively into Nat.
record SuslinTreeHorizon {ℓ} (T : Set ℓ) (ChainPred AntichainPred : (T → Set ℓ) → Set ℓ) : Set (lsuc ℓ) where
  field
    uncountableTree    : CountablyEmbeddable T → ⊥
    countableBranches  : ∀ (C : T → Set ℓ) → ChainPred C → CountablyEmbeddable (Σ T C)
    countableSlicesCCC : ∀ (A : T → Set ℓ) → AntichainPred A → CountablyEmbeddable (Σ T A)

-- Theorem 35.1 (Constructive Separable → CCC Principle):
-- Whenever a space L possesses a countable dense sequence (denseSeq : Nat → L) meeting every
-- member (U i) of a pairwise-disjoint open-interval family (U : I → L → Set ℓ),
-- the index family I injects constructively into Nat (satisfying the Countable Chain Condition).
separable-implies-ccc :
  ∀ {ℓ} {L : Set ℓ} {I : Set ℓ}
  (denseSeq : Nat → L)
  (U        : I → L → Set ℓ)
  (disj     : ∀ i j x → U i x → U j x → i ≡ j)
  (hit      : (i : I) → Σ Nat (λ n → U i (denseSeq n))) →
  CountablyEmbeddable I
separable-implies-ccc {L = L} denseSeq U disj hit =
  ( (λ i → fst (hit i))
  , (λ i j eqIdx →
      let ptJ : L
          ptJ = denseSeq (fst (hit j))
          inUi : U i ptJ
          inUi = subst (U i) (cong denseSeq eqIdx) (snd (hit i))
      in disj i j ptJ inUi (snd (hit j))) )

-- ============================================================================
-- Exhibit 36: Gödel Numbering, Cantor Pairing & the Lawvere Strange Loop
--   (Georg Cantor 1878, Kurt Gödel 1931, F. William Lawvere 1969, D. Hofstadter 1979)
-- ============================================================================

-- Triangular numbers: cantorTri m = 0 + 1 + … + m = m(m + 1)/2
cantorTri : Nat → Nat
cantorTri zero    = zero
cantorTri (suc m) = suc (m + cantorTri m)

-- Georg Cantor's 1878 diagonal pairing polynomial: π(x, y) = y + tri(x + y)
cantorPair : Nat × Nat → Nat
cantorPair (x , y) = y + cantorTri (x + y)

-- Diagonal zig-zag step across the first quadrant ℕ × ℕ:
--   (0, y)     ↦ (y + 1, 0)   (wrap to base of next diagonal s + 1)
--   (x + 1, y) ↦ (x, y + 1)   (climb up-left along diagonal s)
cantorStep : Nat × Nat → Nat × Nat
cantorStep (zero  , y) = (suc y , zero)
cantorStep (suc x , y) = (x     , suc y)

cantorUnpair : Nat → Nat × Nat
cantorUnpair zero    = (zero , zero)
cantorUnpair (suc n) = cantorStep (cantorUnpair n)

-- Theorem 36.1: Stepping along Cantor's diagonal walk increments cantorPair by exactly 1.
cantorPair-step : ∀ p → cantorPair (cantorStep p) ≡ suc (cantorPair p)
cantorPair-step (zero  , y) = cong cantorTri (+-zeroʳ-Nat (suc y))
cantorPair-step (suc x , y) = cong (λ s → suc (y + cantorTri s)) (+-sucʳ-Nat x y)

-- Theorem 36.2 (Right Inverse of Cantor Pairing): cantorPair (cantorUnpair n) ≡ n.
cantorPair-unpair : ∀ n → cantorPair (cantorUnpair n) ≡ n
cantorPair-unpair zero    = refl
cantorPair-unpair (suc n) =
  begin
    cantorPair (cantorStep (cantorUnpair n)) ≡⟨ cantorPair-step (cantorUnpair n) ⟩
    suc (cantorPair (cantorUnpair n))        ≡⟨ cong suc (cantorPair-unpair n) ⟩
    suc n                                    ∎

private
  cantorUnpair-slide : ∀ k n x y →
    cantorUnpair n ≡ (k + x , y) →
    cantorUnpair (k + n) ≡ (x , k + y)
  cantorUnpair-slide zero    _ _ _ eq = eq
  cantorUnpair-slide (suc k) n x y eq =
    begin
      cantorUnpair (suc (k + n))
        ≡⟨ cong cantorUnpair (sym (+-sucʳ-Nat k n)) ⟩
      cantorUnpair (k + suc n)
        ≡⟨ cantorUnpair-slide k (suc n) x (suc y) (cong cantorStep eq) ⟩
      (x , k + suc y)
        ≡⟨ cong (λ w → (x , w)) (+-sucʳ-Nat k y) ⟩
      (x , suc (k + y)) ∎

  cantorUnpair-tri : ∀ s → cantorUnpair (cantorTri s) ≡ (s , zero)
  cantorUnpair-tri zero    = refl
  cantorUnpair-tri (suc s) =
    cong cantorStep
      (trans
        (cantorUnpair-slide s (cantorTri s) zero zero
          (trans (cantorUnpair-tri s)
                 (cong (λ w → (w , zero)) (sym (+-zeroʳ-Nat s)))))
        (cong (λ w → (zero , w)) (+-zeroʳ-Nat s)))

-- Theorem 36.3 (Left Inverse of Cantor Pairing): cantorUnpair (cantorPair p) ≡ p.
-- Together with cantorPair-unpair, establishes the exact constructive bijection ℕ × ℕ ≃ ℕ!
cantorUnpair-pair : ∀ p → cantorUnpair (cantorPair p) ≡ p
cantorUnpair-pair (x , y) =
  trans
    (cantorUnpair-slide y (cantorTri (x + y)) x zero
      (trans (cantorUnpair-tri (x + y))
             (cong (λ w → (w , zero)) (+-comm-Nat x y))))
    (cong (λ w → (x , w)) (+-zeroʳ-Nat y))

-- Inductive Syntax Trees & Lossless Gödel Arithmetic Coding
data GodelTree : Set where
  gAtom : Nat → GodelTree
  gNode : GodelTree → GodelTree → GodelTree

godelEncode : GodelTree → Nat
godelEncode (gAtom k)   = cantorPair (zero , k)
godelEncode (gNode l r) = cantorPair (suc zero , cantorPair (godelEncode l , godelEncode r))

private
  pair-fst-eq : ∀ {A B : Set} {x₁ x₂ : A} {y₁ y₂ : B} → (x₁ , y₁) ≡ (x₂ , y₂) → x₁ ≡ x₂
  pair-fst-eq = cong fst

  pair-snd-eq : ∀ {A B : Set} {x₁ x₂ : A} {y₁ y₂ : B} → (x₁ , y₁) ≡ (x₂ , y₂) → y₁ ≡ y₂
  pair-snd-eq = cong snd

  zero-ne-suc : ∀ {n} → zero ≡ suc n → ⊥
  zero-ne-suc ()

  suc-ne-zero : ∀ {n} → suc n ≡ zero → ⊥
  suc-ne-zero ()

  cantorPair-inj : ∀ p₁ p₂ → cantorPair p₁ ≡ cantorPair p₂ → p₁ ≡ p₂
  cantorPair-inj p₁ p₂ eq =
    begin
      p₁                             ≡⟨ sym (cantorUnpair-pair p₁) ⟩
      cantorUnpair (cantorPair p₁)   ≡⟨ cong cantorUnpair eq ⟩
      cantorUnpair (cantorPair p₂)   ≡⟨ cantorUnpair-pair p₂ ⟩
      p₂                             ∎

-- Theorem 36.4 (Lossless Gödel Syntax-Tree Injectivity):
-- Distinct formal syntax trees never collide under Gödel numbering.
godelEncode-injective : ∀ t₁ t₂ → godelEncode t₁ ≡ godelEncode t₂ → t₁ ≡ t₂
godelEncode-injective (gAtom k₁) (gAtom k₂) eq =
  cong gAtom (pair-snd-eq (cantorPair-inj (zero , k₁) (zero , k₂) eq))
godelEncode-injective (gAtom k₁) (gNode l₂ r₂) eq =
  ⊥-elim (zero-ne-suc (pair-fst-eq
    (cantorPair-inj (zero , k₁) (suc zero , cantorPair (godelEncode l₂ , godelEncode r₂)) eq)))
godelEncode-injective (gNode l₁ r₁) (gAtom k₂) eq =
  ⊥-elim (suc-ne-zero (pair-fst-eq
    (cantorPair-inj (suc zero , cantorPair (godelEncode l₁ , godelEncode r₁)) (zero , k₂) eq)))
godelEncode-injective (gNode l₁ r₁) (gNode l₂ r₂) eq =
  let outerEq = cantorPair-inj
                  (suc zero , cantorPair (godelEncode l₁ , godelEncode r₁))
                  (suc zero , cantorPair (godelEncode l₂ , godelEncode r₂))
                  eq
      innerEq = cantorPair-inj
                  (godelEncode l₁ , godelEncode r₁)
                  (godelEncode l₂ , godelEncode r₂)
                  (pair-snd-eq outerEq)
  in cong₂ gNode
       (godelEncode-injective l₁ l₂ (pair-fst-eq innerEq))
       (godelEncode-injective r₁ r₂ (pair-snd-eq innerEq))

-- Theorem 36.5 (F. William Lawvere's Categorical Fixed-Point Theorem, 1969):
-- If g : A → (A → B) is surjective, then every endomap f : B → B possesses a fixed point b ≡ f b.
-- Unifies Gödel's 1931 Self-Referential Diagonal Lemma and Cantor's 1891 Diagonal Argument
-- into a single Cartesian-closed Strange Loop!
lawvere-fixed-point :
  ∀ {ℓ₁ ℓ₂} {A : Set ℓ₁} {B : Set ℓ₂}
  (g    : A → (A → B))
  (surj : ∀ (h : A → B) → Σ A (λ a → g a ≡ h))
  (f    : B → B) →
  Σ B (λ b → b ≡ f b)
lawvere-fixed-point {A = A} {B = B} g surj f =
  let diag : A → B
      diag a = f (g a a)
      witness = surj diag
      a₀      = fst witness
      b       = g a₀ a₀
  in ( b , cong (λ h → h a₀) (snd witness) )

-- Corollary 36.6 (Cantor's Diagonal No-Surjection Theorem deduced from Lawvere's Strange Loop):
bool-not-no-fixpoint : ∀ (b : Bool) → b ≡ not b → ⊥
bool-not-no-fixpoint true  ()
bool-not-no-fixpoint false ()

cantor-no-bool-surjection :
  ∀ {ℓ} {A : Set ℓ}
  (g    : A → (A → Bool))
  (surj : ∀ (h : A → Bool) → Σ A (λ a → g a ≡ h)) →
  ⊥
cantor-no-bool-surjection g surj =
  let fp = lawvere-fixed-point g surj not
  in bool-not-no-fixpoint (fst fp) (snd fp)

-- ============================================================================
-- Historical & Mathematical Metadata for Exhibits 34 - 36
-- ============================================================================

meta34-SierpinskiArrowhead : SpiralExhibitMeta
meta34-SierpinskiArrowhead = mkMeta "34" "34-sierpinski-arrowhead" "Vol. VIII · Arithmetic & Fractals"
  "Sierpiński Arrowhead Curve & Pascal's Triangle mod 2"
  "Édouard Lucas & Wacław Sierpiński" "1878 / 1915"
  "C(a+b, a) ≡ 1 (mod 2) ⇔ (a & b) = 0\nA → B-A-B, B → A+B+A , 2^(d_H) = 3"
  "By Lucas's 1878 theorem, odd entries of Pascal's triangle correspond to carry-free binary sums and carve Sierpiński's 1915 branching gasket, traced continuously by a single-stroke ±60° arrowhead spiral of dimension log₂ 3."

meta35-SuslinTree : SpiralExhibitMeta
meta35-SuslinTree = mkMeta "35" "35-suslin-tree-ccc" "Vol. VIII · Set-Theoretic Horizon"
  "Suslin Tree & the Countable Chain Condition (ccc)"
  "Mikhail Suslin, Ronald Jensen, R. Solovay & S. Tennenbaum" "1920 / 1968 / 1971"
  "Separable(L) ⇒ CCC(L)   [ZFC theorem]\nCCC(L) ⇒ Separable(L)   [independent]"
  "Suslin's posthumous 1920 Problem 3 asked whether replacing Cantor's countable dense set by countable cellularity (ccc) still characterizes ℝ; Jensen (1968, ♢ in L) built Suslin trees while Solovay & Tennenbaum (1971) forced SH."

meta36-GodelLawvere : SpiralExhibitMeta
meta36-GodelLawvere = mkMeta "36" "36-godel-cantor-strange-loop" "Vol. VIII · Metamathematics"
  "Gödel Numbering, Cantor Pairing & Lawvere Strange Loop"
  "Georg Cantor, Kurt Gödel, F. W. Lawvere & D. Hofstadter" "1878 / 1931 / 1969"
  "π(x,y) = (x+y)(x+y+1)/2 + y : ℕ² ≃ ℕ\ng : A ↠ (A → B)  ⇒  ∀f, ∃b, f(b) = b"
  "Cantor's 1878 diagonal spiral folds ℕ×ℕ into ℕ so Gödel (1931) could arithmetize syntax into numbers; Lawvere (1969) distilled self-reference into one universal fixed-point loop diag(a) = f(g(a)(a)), Hofstadter's Strange Loop."
