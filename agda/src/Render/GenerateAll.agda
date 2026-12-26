{-# OPTIONS --safe --without-K #-}

-- | Single-Source-of-Truth Museum SVG Generator (100% Pure --safe Agda).
--   Computes all 40 animated spiral exhibit SVGs + 2 Vol. VI theorem-wing SVGs
--   + 00-unification-map.svg (43 animated SVGs total) directly from the formal catalog.

module Render.GenerateAll where

open import Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.String using (primShowNat)
open import Vol1Planar
open import Vol2Space
open import Vol3HigherDim
open import Vol4InfiniteDim
open import Vol5GodelCTC
open import Vol7BeyondErlangen
open import Vol8ArithmeticHorizons
open import Vol8Metamathematics
open import Vol9LanglandsSanctuary
open import Vol6Unification
open import Render.SvgEngine
open import Overture00Leibniz

-- ============================================================================
-- Helper Geometry Combinators
-- ============================================================================

polarPt : Float → Float → Pt2
polarPt r θ = (r *f primFloatCos θ , r *f primFloatSin θ)

sumPt2Acc : Float → Float → List Pt2 → Pt2
sumPt2Acc ax ay []         = (ax , ay)
sumPt2Acc ax ay (p ∷ rest) = sumPt2Acc (ax +f fst p) (ay +f snd p) rest

sumPt2 : List Pt2 → Pt2
sumPt2 = sumPt2Acc 0.0 0.0

-- Midpoint quadrature for Fresnel Clothoid integrals C(s), S(s)
fresnelPt : Float → Float → Pt2
fresnelPt scale s =
  let n   = 70
      nF  = primNatToFloat n
      ds  = s /f nF
      scalePair : Pt2 → Pt2
      scalePair p = (scale *f fst p , scale *f snd p)
      pts = mapList
              (λ k →
                let u  = (primNatToFloat k +f 0.5) *f ds
                    φ  = 1.57079632679 *f (u *f u)
                in (primFloatCos φ *f ds , primFloatSin φ *f ds))
              (sampleIndices (n - 1))
  in scalePair (sumPt2 pts)

-- ============================================================================
-- Vol. I Exhibits (01 - 11)
-- ============================================================================

svg01-Archimedean : String
svg01-Archimedean =
  let d = pointsToPathD (sampleCurve 320 0.0 (6.0 *f πF) (λ θ → polarPt (4.0 +f (9.1 *f θ)) θ))
      -- Constant turn-spacing markers along +x axis at θ = 2π, 4π, 6π
      r1 = fmtF (stageCX +f (4.0 +f (9.1 *f τF)))
      r2 = fmtF (stageCX +f (4.0 +f (9.1 *f (2.0 *f τF))))
      r3 = fmtF (stageCX +f (4.0 +f (9.1 *f (3.0 *f τF))))
      cy = fmtF stageCY
      ticks = concatStr
        ( "<circle cx=\"" ++s r1 ++s "\" cy=\"" ++s cy ++s "\" r=\"3\" fill=\"#38bdf8\"/>\n"
        ∷ "<circle cx=\"" ++s r2 ++s "\" cy=\"" ++s cy ++s "\" r=\"3\" fill=\"#38bdf8\"/>\n"
        ∷ "<circle cx=\"" ++s r3 ++s "\" cy=\"" ++s cy ++s "\" r=\"3\" fill=\"#38bdf8\"/>\n"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#64748b\" font-size=\"10.5\" font-family=\"monospace\">Δr = 2πb (constant turn separation)</text>\n"
        ∷ [] )
  in renderExhibitCard meta01-Archimedean vol1Palette polarGrid2D
       (ticks ++s animatedCurveSVG d "#fbbf24" "glow-01" "6.5s")

svg02-Fermat : String
svg02-Fermat =
  let armPos = pointsToPathD (sampleCurve 300 0.0 (7.0 *f πF) (λ θ → polarPt (36.5 *f primFloatSqrt θ) θ))
      armNeg = pointsToPathD (sampleCurve 300 0.0 (7.0 *f πF) (λ θ → polarPt (negF (36.5 *f primFloatSqrt θ)) θ))
      body   = concatStr
        ( staticSubCurveSVG armNeg "#38bdf8" "stroke-width=\"2.2\" stroke-opacity=\"0.82\" stroke-dasharray=\"5 3\""
        ∷ animatedCurveSVG armPos "#fbbf24" "glow-02" "7s"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#38bdf8\" font-size=\"10.5\" font-family=\"monospace\">Dual branches: +a√θ (gold) &amp; -a√θ (cyan)</text>\n"
        ∷ [] )
  in renderExhibitCard meta02-Fermat vol1Palette polarGrid2D body

svg03-Hyperbolic : String
svg03-Hyperbolic =
  let a    = 130.0
      asymY = stageCY -f a
      d    = pointsToPathD (sampleCurve 340 0.72 (9.5 *f πF) (λ θ → polarPt (a /f θ) θ))
      asym = concatStr
        ( svgLine 44.0 asymY 488.0 asymY "#38bdf8" "stroke-width=\"1.4\" stroke-dasharray=\"6 4\""
        ∷ "<text x=\"50\" y=\"" ++s fmtF (asymY -f 7.0) ++s "\" fill=\"#38bdf8\" font-size=\"10.5\" font-family=\"monospace\">asymptote y = a (lim r·sin θ = a)</text>\n"
        ∷ [] )
  in renderExhibitCard meta03-Hyperbolic vol1Palette polarGrid2D
       (asym ++s animatedCurveSVG d "#fbbf24" "glow-03" "6.5s")

svg04-Lituus : String
svg04-Lituus =
  let d = pointsToPathD (sampleCurve 340 0.36 (9.0 *f πF) (λ θ → polarPt (112.0 /f primFloatSqrt θ) θ))
      note = concatStr
        ( svgLine stageCX stageCY 495.0 stageCY "#38bdf8" "stroke-width=\"1.5\" stroke-dasharray=\"6 4\""
        ∷ "<text x=\"46\" y=\"440\" fill=\"#38bdf8\" font-size=\"10.5\" font-family=\"monospace\">polar-axis asymptote y → 0 as θ → 0⁺ (r²θ = a²)</text>\n"
        ∷ [] )
  in renderExhibitCard meta04-Lituus vol1Palette polarGrid2D
       (note ++s animatedCurveSVG d "#fbbf24" "glow-04" "6.5s")

svg05-Logarithmic : String
svg05-Logarithmic =
  let d = pointsToPathD (sampleCurve 340 0.0 (7.5 *f πF) (λ θ → polarPt (4.6 *f primFloatExp (0.155 *f θ)) θ))
      rays = "<text x=\"46\" y=\"440\" fill=\"#64748b\" font-size=\"10.5\" font-family=\"monospace\">Eadem mutata resurgo — scaling ≡ rotation</text>\n"
  in renderExhibitCard meta05-Logarithmic vol1Palette polarGrid2D
       (rays ++s animatedCurveSVG d "#fbbf24" "glow-05" "6.5s")

svg06-Golden : String
svg06-Golden =
  -- Golden growth rate b = (2/π) ln φ ≈ 0.3063489
  let b    = 0.30634896
      d    = pointsToPathD (sampleCurve 320 0.0 (5.5 *f πF) (λ θ → polarPt (3.2 *f primFloatExp (b *f θ)) θ))
      -- Quarter-turn golden radii markers θ = k·π/2
      qPts = mapList
               (λ k →
                 let θ = primNatToFloat k *f (0.5 *f πF)
                     (sx , sy) = toScreen (polarPt (3.2 *f primFloatExp (b *f θ)) θ)
                 in svgCircle sx sy 3.6 "#38bdf8" "#070b15" "stroke-width=\"1.8\"")
               (sampleIndices 11)
      lbl  = "<text x=\"46\" y=\"440\" fill=\"#38bdf8\" font-size=\"10.5\" font-family=\"monospace\">Quarter-turn nodes scale by φ = (1+√5)/2 ≈ 1.618</text>\n"
  in renderExhibitCard meta06-Golden vol1Palette polarGrid2D
       (animatedCurveSVG d "#fbbf24" "glow-06" "6.5s" ++s concatStr qPts ++s lbl)

svg07-Clothoid : String
svg07-Clothoid =
  let sc         = 185.0
      d          = pointsToPathD (sampleCurve 320 -3.1 3.1 (fresnelPt sc))
      (fx1 , fy1) = toScreen (sc *f 0.5 , sc *f 0.5)
      (fx2 , fy2) = toScreen (negF (sc *f 0.5) , negF (sc *f 0.5))
      foci = concatStr
        ( svgCircle fx1 fy1 5.0 "#38bdf8" "none" "stroke-width=\"1.5\" stroke-dasharray=\"2 2\""
        ∷ svgCircle fx2 fy2 5.0 "#38bdf8" "none" "stroke-width=\"1.5\" stroke-dasharray=\"2 2\""
        ∷ "<text x=\"46\" y=\"440\" fill=\"#38bdf8\" font-size=\"10.5\" font-family=\"monospace\">Cornu foci ±(C(∞), S(∞)) — curvature κ(s) = a·s</text>\n"
        ∷ [] )
  in renderExhibitCard meta07-Clothoid vol1Palette polarGrid2D
       (foci ++s animatedCurveSVG d "#fbbf24" "glow-07" "7.5s")

svg08-Cotes : String
svg08-Cotes =
  -- Three regimes of Cotes's inverse-cube central force orbits:
  -- 1) 1/r = cosh(kθ)/a  (Poinsot/Cotes bounded petal)
  -- 2) 1/r = sinh(kθ)/a  (Cotes hyperbolic-sine spiral)
  -- 3) 1/r = exp(kθ)/a   (critical logarithmic spiral separator)
  let dSinh = pointsToPathD (sampleCurve 280 0.38 (5.0 *f πF) (λ θ → polarPt (68.0 /f primFloatSinh (0.32 *f θ)) θ))
      dCosh = pointsToPathD (sampleCurve 260 -7.0 7.0 (λ θ → polarPt (155.0 /f primFloatCosh (0.42 *f θ)) θ))
      dCrit = pointsToPathD (sampleCurve 240 -2.2 (4.5 *f πF) (λ θ → polarPt (72.0 *f primFloatExp (negF (0.32 *f θ))) θ))
      body  = concatStr
        ( staticSubCurveSVG dCosh "#38bdf8" "stroke-width=\"1.7\" stroke-opacity=\"0.72\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG dCrit "#a78bfa" "stroke-width=\"1.5\" stroke-opacity=\"0.65\""
        ∷ animatedCurveSVG dSinh "#fbbf24" "glow-08" "6.5s"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#94a3b8\" font-size=\"10.2\" font-family=\"monospace\">3 Binet regimes: sinh (gold), cosh (cyan), exp (violet)</text>\n"
        ∷ [] )
  in renderExhibitCard meta08-Cotes vol1Palette polarGrid2D body

-- Theodorus helper: step through n = 1..17 exact Pythagorean right triangles
private
  theodorusVertices : Nat → Nat → Float → List Pt2
  theodorusVertices zero    _ _ = []
  theodorusVertices (suc f) n θ =
    let r   = 41.0 *f primFloatSqrt (primNatToFloat n)
        pt  = toScreen (polarPt r θ)
        dθ  = primFloatATan2 1.0 (primFloatSqrt (primNatToFloat n))
    in pt ∷ theodorusVertices f (suc n) (θ +f dθ)

svg09-Theodorus : String
svg09-Theodorus =
  let pts   = theodorusVertices 17 1 0.0
      pathD = pointsToPathD (toScreen (0.0 , 0.0) ∷ pts)
      spokes = concatStr (mapList
                 (λ p → svgLine stageCX stageCY (fst p) (snd p) "#38bdf8" "stroke-width=\"1.1\" stroke-opacity=\"0.48\"")
                 pts)
      dots   = concatStr (mapList
                 (λ p → svgCircle (fst p) (snd p) 3.4 "#fbbf24" "#0f172a" "stroke-width=\"1.6\"")
                 pts)
      lbl    = "<text x=\"46\" y=\"440\" fill=\"#38bdf8\" font-size=\"10.5\" font-family=\"monospace\">17 unit-leg right triangles: r_n = √1, √2, …, √17</text>\n"
  in renderExhibitCard meta09-Theodorus vol1Palette polarGrid2D
       (spokes ++s animatedCurveSVG pathD "#fbbf24" "glow-09" "7s" ++s dots ++s lbl)

-- Ulam spiral lattice generator: walks 1..225 on a 15x15 integer spiral grid
private
  -- Encode 4 lattice directions by Nat dir ∈ {0:right, 1:up, 2:left, 3:down}
  turnDir : Nat → Nat
  turnDir 0 = 1
  turnDir 1 = 2
  turnDir 2 = 3
  turnDir _ = 0

  dirDelta : Nat → Pt2
  dirDelta 0 = ( 1.0 ,  0.0)
  dirDelta 1 = ( 0.0 ,  1.0)
  dirDelta 2 = (-1.0 ,  0.0)
  dirDelta _ = ( 0.0 , -1.0)

  ulamWalk : Nat → Nat → Float → Float → Nat → Nat → Nat → Nat → List (Nat × Pt2)
  ulamWalk zero    _ _ _ _   _      _      _    = []
  ulamWalk (suc f) n x y dir segLen remLen legs with remLen == 1 | legs == 1
  ... | true  | true  =
    (n , toScreen (x *f 23.0 , y *f 23.0)) ∷
      ulamWalk f (suc n) (x +f fst (dirDelta dir)) (y +f snd (dirDelta dir)) (turnDir dir) (suc segLen) (suc segLen) 0
  ... | true  | false =
    (n , toScreen (x *f 23.0 , y *f 23.0)) ∷
      ulamWalk f (suc n) (x +f fst (dirDelta dir)) (y +f snd (dirDelta dir)) (turnDir dir) segLen segLen 1
  ... | false | _     =
    (n , toScreen (x *f 23.0 , y *f 23.0)) ∷
      ulamWalk f (suc n) (x +f fst (dirDelta dir)) (y +f snd (dirDelta dir)) dir segLen (remLen - 1) legs

svg10-Ulam : String
svg10-Ulam =
  let cells = ulamWalk 196 1 0.0 0.0 0 1 1 0
      gridPath = pointsToPathD (mapList snd cells)
      nodes = concatStr (mapList
                (λ (np : Nat × Pt2) →
                  let n  = fst np
                      px = fst (snd np)
                      py = snd (snd np)
                  in if isPrimeNat n
                     then svgCircle px py 5.0 "#fbbf24" "#fbbf24" "class=\"pulse-node\" fill-opacity=\"0.88\""
                     else svgCircle px py 1.6 "#334155" "#334155" "")
                cells)
      lbl = "<text x=\"46\" y=\"440\" fill=\"#fbbf24\" font-size=\"10.5\" font-family=\"monospace\">Primes verified via Agda isPrimeNat on 14×14 spiral</text>\n"
  in renderExhibitCard meta10-Ulam vol1Palette ""
       (staticSubCurveSVG gridPath "#1e293b" "stroke-width=\"1.2\"" ++s nodes ++s lbl)

svg11-Smith : String
svg11-Smith =
  let R₀ = 166.0
      -- Constant-resistance circles: center (r/(r+1) R₀, 0), radius R₀/(r+1)
      rCircle : Float → String
      rCircle r =
        let rad = R₀ /f (r +f 1.0)
            cx  = stageCX +f ((r /f (r +f 1.0)) *f R₀)
        in svgCircle cx stageCY rad "#1e3a5f" "none" "stroke-width=\"1.1\""
      smithGrid = concatStr
        ( svgCircle stageCX stageCY R₀ "#38bdf8" "none" "stroke-width=\"1.5\" stroke-opacity=\"0.7\""
        ∷ rCircle 0.33 ∷ rCircle 1.0 ∷ rCircle 3.0
        ∷ svgLine (stageCX -f R₀) stageCY (stageCX +f R₀) stageCY "#1e3a5f" "stroke-width=\"1.1\""
        ∷ "<text x=\"46\" y=\"440\" fill=\"#38bdf8\" font-size=\"10.5\" font-family=\"monospace\">|Γ| &lt; 1 unit disk (Re z &gt; 0) — lossy match spiral</text>\n"
        ∷ [] )
      d = pointsToPathD (sampleCurve 320 0.0 (6.5 *f πF)
            (λ t → polarPt (R₀ *f (0.94 *f primFloatExp (negF (0.125 *f t)))) (0.6 +f t)))
  in renderExhibitCard meta11-Smith vol1Palette smithGrid
       (animatedCurveSVG d "#fbbf24" "glow-11" "6.5s")

-- ============================================================================
-- Vol. II Exhibits (12 - 18): 3D Space Spirals & Helices
-- ============================================================================

svg12-Helix : String
svg12-Helix =
  let R = 95.0
      d = pointsToPathD (sampleCurve 340 (negF (4.2 *f πF)) (4.2 *f πF)
            (λ t → iso3D (R *f primFloatCos t , (R *f primFloatSin t , 10.5 *f t))))
      topRing = pointsToPathD (sampleCurve 80 0.0 τF
                  (λ t → iso3D (R *f primFloatCos t , (R *f primFloatSin t , 10.5 *f (4.2 *f πF)))))
      botRing = pointsToPathD (sampleCurve 80 0.0 τF
                  (λ t → iso3D (R *f primFloatCos t , (R *f primFloatSin t , negF (10.5 *f (4.2 *f πF))))))
      body = concatStr
        ( staticSubCurveSVG topRing "#1e3a5f" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ staticSubCurveSVG botRing "#1e3a5f" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ animatedCurveSVG d "#22d3ee" "glow-12" "7s"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#22d3ee\" font-size=\"10.5\" font-family=\"monospace\">Constant κ = R/(R²+h²) , constant τ = h/(R²+h²)</text>\n"
        ∷ [] )
  in renderExhibitCard meta12-Helix vol2Palette axesGrid3D body

svg13-Lancret : String
svg13-Lancret =
  -- Generalized helix on a parabolic/varying-radius cylinder with τ/κ = const
  let d = pointsToPathD (sampleCurve 340 0.4 (7.2 *f πF)
            (λ t →
              let r = 18.0 +f (5.4 *f t)
                  z = -135.0 +f (12.2 *f t)
              in iso3D (r *f primFloatCos t , (0.62 *f (r *f primFloatSin t) , z))))
      lbl = "<text x=\"46\" y=\"440\" fill=\"#a78bfa\" font-size=\"10.5\" font-family=\"monospace\">Variable κ(s), constant inclination ⟨T(s), u⟩ = cos α</text>\n"
  in renderExhibitCard meta13-Lancret vol2Palette axesGrid3D
       (animatedCurveSVG d "#22d3ee" "glow-13" "7s" ++s lbl)

svg14-Loxodrome : String
svg14-Loxodrome =
  let R = 142.0
      k = 0.115
      d = pointsToPathD (sampleCurve 400 (negF (7.5 *f πF)) (7.5 *f πF)
            (λ θ →
              let u = k *f θ
              in iso3D (R *f (sechF u *f primFloatCos θ) ,
                       (R *f (sechF u *f primFloatSin θ) ,
                        R *f primFloatTanh u))))
      eqRing  = pointsToPathD (sampleCurve 90 0.0 τF (λ φ → iso3D (R *f primFloatCos φ , (R *f primFloatSin φ , 0.0))))
      mer1    = pointsToPathD (sampleCurve 90 0.0 τF (λ φ → iso3D (R *f primFloatCos φ , (0.0 , R *f primFloatSin φ))))
      mer2    = pointsToPathD (sampleCurve 90 0.0 τF (λ φ → iso3D (0.0 , (R *f primFloatCos φ , R *f primFloatSin φ))))
      body = concatStr
        ( staticSubCurveSVG eqRing "#1e3a5f" "stroke-width=\"1.2\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG mer1   "#172554" "stroke-width=\"1\""
        ∷ staticSubCurveSVG mer2   "#172554" "stroke-width=\"1\""
        ∷ animatedCurveSVG d "#22d3ee" "glow-14" "8s"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#22d3ee\" font-size=\"10.5\" font-family=\"monospace\">Constant compass bearing on S² (stereographic → log spiral)</text>\n"
        ∷ [] )
  in renderExhibitCard meta14-Loxodrome vol2Palette axesGrid3D body

svg15-Conical : String
svg15-Conical =
  let d = pointsToPathD (sampleCurve 340 0.0 (7.5 *f πF)
            (λ θ →
              let r = 5.2 *f θ
              in iso3D (r *f primFloatCos θ , (r *f primFloatSin θ , -130.0 +f (2.15 *f r)))))
      shadow = pointsToPathD (sampleCurve 220 0.0 (7.5 *f πF)
                 (λ θ →
                   let r = 5.2 *f θ
                   in iso3D (r *f primFloatCos θ , (r *f primFloatSin θ , -130.0))))
      rim = pointsToPathD (sampleCurve 90 0.0 τF
              (λ φ →
                let r = 5.2 *f (7.5 *f πF)
                in iso3D (r *f primFloatCos φ , (r *f primFloatSin φ , -130.0 +f (2.15 *f r)))))
      body = concatStr
        ( staticSubCurveSVG shadow "#a78bfa" "stroke-width=\"1.2\" stroke-opacity=\"0.42\" stroke-dasharray=\"3 3\""
        ∷ staticSubCurveSVG rim    "#1e3a5f" "stroke-width=\"1\" stroke-dasharray=\"4 3\""
        ∷ animatedCurveSVG d "#22d3ee" "glow-15" "7s"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#a78bfa\" font-size=\"10.5\" font-family=\"monospace\">Cone x²+y² = z²/c² with planar spiral shadow below</text>\n"
        ∷ [] )
  in renderExhibitCard meta15-Conical vol2Palette axesGrid3D body

svg16-TorusKnot : String
svg16-TorusKnot =
  let R = 108.0
      r = 42.0
      -- (p, q) = (2, 7) toroidal knot on T^2
      d = pointsToPathD (sampleCurve 420 0.0 τF
            (λ t →
              let ρ = R +f (r *f primFloatCos (7.0 *f t))
                  z = r *f primFloatSin (7.0 *f t)
              in iso3D (ρ *f primFloatCos (2.0 *f t) , (ρ *f primFloatSin (2.0 *f t) , z))))
      outerT = pointsToPathD (sampleCurve 90 0.0 τF (λ φ → iso3D ((R +f r) *f primFloatCos φ , ((R +f r) *f primFloatSin φ , 0.0))))
      innerT = pointsToPathD (sampleCurve 90 0.0 τF (λ φ → iso3D ((R -f r) *f primFloatCos φ , ((R -f r) *f primFloatSin φ , 0.0))))
      body = concatStr
        ( staticSubCurveSVG outerT "#1e293b" "stroke-width=\"1\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG innerT "#1e293b" "stroke-width=\"1\" stroke-dasharray=\"4 3\""
        ∷ animatedCurveSVG d "#22d3ee" "glow-16" "8s"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#22d3ee\" font-size=\"10.5\" font-family=\"monospace\">(p, q) = (2, 7) torus knot in π₁(T²) ≅ ℤ × ℤ</text>\n"
        ∷ [] )
  in renderExhibitCard meta16-TorusKnot vol2Palette axesGrid3D body

svg17-DNA : String
svg17-DNA =
  let R   = 82.0
      Δφ  = 2.44   -- Asymmetric B-DNA groove offset (~140° minor / ~220° major groove)
      t₀  = negF (3.2 *f πF)
      t₁  = 3.2 *f πF
      ptS1 : Float → Pt2
      ptS1 t = iso3D (R *f primFloatCos t , (R *f primFloatSin t , 14.2 *f t))
      ptS2 : Float → Pt2
      ptS2 t = iso3D (R *f primFloatCos (t +f Δφ) , (R *f primFloatSin (t +f Δφ) , 14.2 *f t))
      d1 = pointsToPathD (sampleCurve 280 t₀ t₁ ptS1)
      d2 = pointsToPathD (sampleCurve 280 t₀ t₁ ptS2)
      rungs = concatStr (mapList
                (λ k →
                  let t = t₀ +f ((primNatToFloat k /f 22.0) *f (t₁ -f t₀))
                      (x₁ , y₁) = toScreen (ptS1 t)
                      (x₂ , y₂) = toScreen (ptS2 t)
                  in svgLine x₁ y₁ x₂ y₂ "#fbbf24" "stroke-width=\"1.6\" stroke-opacity=\"0.65\"")
                (sampleIndices 22))
      body = concatStr
        ( rungs
        ∷ staticSubCurveSVG d2 "#a78bfa" "stroke-width=\"2.4\" stroke-opacity=\"0.9\""
        ∷ animatedCurveSVG d1 "#22d3ee" "glow-17" "7s"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#a78bfa\" font-size=\"10.5\" font-family=\"monospace\">Asymmetric Δφ ≈ 140°: major &amp; minor grooves + base rungs</text>\n"
        ∷ [] )
  in renderExhibitCard meta17-DNA vol2Palette axesGrid3D body

svg18-Superhelix : String
svg18-Superhelix =
  let R  = 96.0
      h  = 14.0
      a  = 21.0
      ω  = 11.0
      t₀ = negF (2.8 *f πF)
      t₁ = 2.8 *f πF
      -- Moving Frenet normal N = (-cos t, -sin t, 0) & binormal B ≈ (sin t, -cos t, R/L)
      superPt : Float → Pt2
      superPt t =
        let c  = primFloatCos t
            s  = primFloatSin t
            cw = primFloatCos (ω *f t)
            sw = primFloatSin (ω *f t)
            x  = (R *f c) +f (a *f ((negF c *f cw) +f (0.22 *f (s *f sw))))
            y  = (R *f s) +f (a *f ((negF s *f cw) -f (0.22 *f (c *f sw))))
            z  = (h *f t) +f (a *f (0.95 *f sw))
        in iso3D (x , (y , z))
      backboneD = pointsToPathD (sampleCurve 180 t₀ t₁ (λ t → iso3D (R *f primFloatCos t , (R *f primFloatSin t , h *f t))))
      superD    = pointsToPathD (sampleCurve 460 t₀ t₁ superPt)
  in renderExhibitCard meta18-Superhelix vol2Palette axesGrid3D
       (staticSubCurveSVG backboneD "#a78bfa" "stroke-width=\"1.3\" stroke-opacity=\"0.5\" stroke-dasharray=\"4 3\""
        ++s animatedCurveSVG superD "#22d3ee" "glow-18" "8s"
        ++s "<text x=\"46\" y=\"440\" fill=\"#22d3ee\" font-size=\"10.5\" font-family=\"monospace\">Coiled-coil secondary helix along Frenet (N, B) tube</text>\n")

-- ============================================================================
-- Vol. III Exhibits (19 - 20): Higher-Dimensional Spirals (R^4 & S^3)
-- ============================================================================

svg19-LieMulti : String
svg19-LieMulti =
  -- Damped 4D Lie orbit exp(tA)v in R^4 with two incommensurate-like frequencies (ω₁=1, ω₂=3.6)
  let orbit4D : Float → Pt2
      orbit4D t =
        let r₁ = 155.0 *f primFloatExp (negF (0.042 *f t))
            r₂ = 110.0 *f primFloatExp (negF (0.035 *f t))
            p4 = ( (r₁ *f primFloatCos t , r₁ *f primFloatSin t)
                 , (r₂ *f primFloatCos (3.6 *f t) , 0.35 *f primFloatSin (3.6 *f t)) )
        in stereo4D 1.35 p4
      d = pointsToPathD (sampleCurve 440 0.0 (9.0 *f πF) orbit4D)
      lbl = "<text x=\"46\" y=\"440\" fill=\"#c084fc\" font-size=\"10.5\" font-family=\"monospace\">ℝ⁴ → ℝ² projection of exp(tA)v across 2 eigenplanes</text>\n"
  in renderExhibitCard meta19-LieMulti vol3Palette polarGrid2D
       (animatedCurveSVG d "#c084fc" "glow-19" "8s" ++s lbl)

svg20-Hopf : String
svg20-Hopf =
  -- Stereographic projection of Villarceau-linked Hopf spiral trajectories on S^3 ⊂ C^2
  let hopfCurve : Float → Float → Float → Float → Pt2
      hopfCurve η ω₁ ω₂ φ₀ =
        let cη = primFloatCos η
            sη = primFloatSin η
        in stereo4D 1.45
             ( (115.0 *f (cη *f primFloatCos ω₁) , 115.0 *f (cη *f primFloatSin ω₁))
             , (115.0 *f (sη *f primFloatCos (ω₂ +f φ₀)) , 0.52 *f (sη *f primFloatSin (ω₂ +f φ₀))) )
      dMain = pointsToPathD (sampleCurve 440 0.0 τF (λ t → hopfCurve 0.72 (3.0 *f t) (5.0 *f t) 0.0))
      dSub1 = pointsToPathD (sampleCurve 340 0.0 τF (λ t → hopfCurve 0.95 (2.0 *f t) (3.0 *f t) 1.05))
      dSub2 = pointsToPathD (sampleCurve 340 0.0 τF (λ t → hopfCurve 0.50 (4.0 *f t) (3.0 *f t) 2.10))
      body = concatStr
        ( staticSubCurveSVG dSub1 "#f472b6" "stroke-width=\"1.5\" stroke-opacity=\"0.62\""
        ∷ staticSubCurveSVG dSub2 "#38bdf8" "stroke-width=\"1.3\" stroke-opacity=\"0.48\""
        ∷ animatedCurveSVG dMain "#c084fc" "glow-20" "8s"
        ∷ "<text x=\"46\" y=\"440\" fill=\"#f472b6\" font-size=\"10.5\" font-family=\"monospace\">Stereographic S³ → ℝ³ projection of Hopf torus fibers</text>\n"
        ∷ [] )
  in renderExhibitCard meta20-Hopf vol3Palette axesGrid3D body

-- ============================================================================
-- Vol. IV Exhibits (21 - 23): Infinite-Dimensional Hilbert Space Spirals
-- ============================================================================

svg21-Schoenberg : String
svg21-Schoenberg =
  -- Spectral Bochner projection of an infinite-dimensional screw line f(t) = ⊕ (1/k) e^{i k t}
  let screwPt : Float → Pt2
      screwPt t =
        let x = (95.0 *f primFloatCos t) +f (38.0 *f primFloatCos (2.0 *f t)) +f (18.0 *f primFloatCos (3.0 *f t))
            y = (95.0 *f primFloatSin t) +f (38.0 *f primFloatSin (2.0 *f t)) +f (18.0 *f primFloatSin (3.0 *f t))
            z = -125.0 +f ((22.0 *f t) +f (20.0 *f primFloatSin (4.0 *f t)))
        in iso3D (x , (y , z))
      d = pointsToPathD (sampleCurve 380 0.0 (3.6 *f πF) screwPt)
      -- Two shifted chords [t₁, s₁] and [t₁+h, s₁+h] illustrating ||f(t+h)-f(s+h)|| = ||f(t)-f(s)||
      (ax , ay) = toScreen (screwPt 1.1)
      (bx , by) = toScreen (screwPt 2.9)
      (cx , cy) = toScreen (screwPt 5.6)
      (dx , dy) = toScreen (screwPt 7.4)
      chords = concatStr
        ( svgLine ax ay bx by "#fbbf24" "stroke-width=\"2\" stroke-dasharray=\"5 3\""
        ∷ svgLine cx cy dx dy "#fbbf24" "stroke-width=\"2\" stroke-dasharray=\"5 3\""
        ∷ svgCircle ax ay 3.5 "#fbbf24" "#fbbf24" ""
        ∷ svgCircle bx by 3.5 "#fbbf24" "#fbbf24" ""
        ∷ svgCircle cx cy 3.5 "#fbbf24" "#fbbf24" ""
        ∷ svgCircle dx dy 3.5 "#fbbf24" "#fbbf24" ""
        ∷ "<text x=\"46\" y=\"440\" fill=\"#fbbf24\" font-size=\"10.5\" font-family=\"monospace\">Equal shifted chords: ‖f(t+h)-f(s+h)‖_ℋ = ‖f(t)-f(s)‖_ℋ</text>\n"
        ∷ [] )
  in renderExhibitCard meta21-Schoenberg vol4Palette axesGrid3D
       (animatedCurveSVG d "#34d399" "glow-21" "7.5s" ++s chords)

svg22-Brownian : String
svg22-Brownian =
  -- Karhunen-Loeve multi-harmonic Wiener / fractional Brownian helix in L^2(Omega)
  let wienerKL : Float → Float → Pt2
      wienerKL H t =
        let w1 = 1.0
            w2 = primFloatPow 3.0 (negF (H +f 0.5))
            w3 = primFloatPow 5.0 (negF (H +f 0.5))
            w4 = primFloatPow 9.0 (negF (H +f 0.5))
            w5 = primFloatPow 15.0 (negF (H +f 0.5))
            x  = 112.0 *f ((w1 *f primFloatCos t) +f (w2 *f primFloatCos (3.0 *f t)) +f (w4 *f primFloatCos (9.0 *f t)))
            y  = 112.0 *f ((w1 *f primFloatSin t) +f (w3 *f primFloatSin (5.0 *f t)) +f (w5 *f primFloatSin (15.0 *f t)))
            z  = -125.0 +f (38.0 *f t)
        in iso3D (x , (y , z))
      dHalf   = pointsToPathD (sampleCurve 440 0.0 (2.1 *f πF) (wienerKL 0.5))
      dSmooth = pointsToPathD (sampleCurve 260 0.0 (2.1 *f πF) (wienerKL 0.88))
  in renderExhibitCard meta22-Brownian vol4Palette axesGrid3D
       (staticSubCurveSVG dSmooth "#60a5fa" "stroke-width=\"1.6\" stroke-opacity=\"0.65\""
        ++s animatedCurveSVG dHalf "#34d399" "glow-22" "8s"
        ++s "<text x=\"46\" y=\"440\" fill=\"#34d399\" font-size=\"10.5\" font-family=\"monospace\">Wiener H=1/2 right-angle helix (green) vs H=0.88 (blue)</text>\n")

svg23-Quantum : String
svg23-Quantum =
  -- Multi-mode Schrodinger unitary evolution |ψ(t)⟩ = ∑ c_n e^{-i E_n t}|n⟩ on the l^2 sphere
  let qPt : Float → Pt2
      qPt t =
        let x = (86.0 *f primFloatCos (1.0 *f t)) +f (52.0 *f primFloatCos (2.414 *f t)) +f (28.0 *f primFloatCos (4.732 *f t))
            y = (86.0 *f primFloatSin (1.0 *f t)) +f (52.0 *f primFloatSin (2.414 *f t)) +f (28.0 *f primFloatSin (4.732 *f t))
        in (x , y)
      d = pointsToPathD (sampleCurve 460 0.0 (7.0 *f πF) qPt)
      hilbertSphere = svgCircle stageCX stageCY 166.0 "#60a5fa" "none" "stroke-width=\"1.2\" stroke-dasharray=\"5 3\" stroke-opacity=\"0.6\""
      lbl = "<text x=\"46\" y=\"440\" fill=\"#34d399\" font-size=\"10.5\" font-family=\"monospace\">Quasi-periodic unitary orbit on Hilbert sphere ‖ψ(t)‖ = 1</text>\n"
  in renderExhibitCard meta23-Quantum vol4Palette polarGrid2D
       (hilbertSphere ++s animatedCurveSVG d "#34d399" "glow-23" "8.5s" ++s lbl)

-- ============================================================================
-- Vol. V Exhibit (24): Kurt Godel's Rotating Spacetime & Closed Timelike Curve
-- ============================================================================

private
  -- Render a small 3D-projected future light cone at azimuthal angle φ and radius R
  -- with outward azimuthal tilt angle `tilt` (0 = upright causal, > π/4 = CTC tipping!)
  renderLightCone : Float → Float → Float → String → String
  renderLightCone R φ tilt color =
    let cx3  = R *f primFloatCos φ
        cy3  = R *f primFloatSin φ
        -- Unit azimuthal tangent (-sin φ, cos φ, 0)
        tx   = negF (primFloatSin φ)
        ty   = primFloatCos φ
        h    = 26.0
        w    = 13.0
        -- Cone axis tilted toward +φ direction by `tilt`
        ax   = h *f (primFloatSin tilt *f tx)
        ay   = h *f (primFloatSin tilt *f ty)
        az   = h *f primFloatCos tilt
        -- Opening rim points (± perpendicular to axis in (φ, t) plane)
        rx1  = ax +f (w *f (primFloatCos tilt *f tx))
        ry1  = ay +f (w *f (primFloatCos tilt *f ty))
        rz1  = az -f (w *f primFloatSin tilt)
        rx2  = ax -f (w *f (primFloatCos tilt *f tx))
        ry2  = ay -f (w *f (primFloatCos tilt *f ty))
        rz2  = az +f (w *f primFloatSin tilt)
        (ox , oy)   = toScreen (iso3D (cx3 , (cy3 , -45.0)))
        (p1x , p1y) = toScreen (iso3D (cx3 +f rx1 , (cy3 +f ry1 , -45.0 +f rz1)))
        (p2x , p2y) = toScreen (iso3D (cx3 +f rx2 , (cy3 +f ry2 , -45.0 +f rz2)))
        mx          = 0.5 *f (p1x +f p2x)
        my          = 0.5 *f (p1y +f p2y)
    in concatStr
         ( "<polygon points=\"" ++s fmtF ox ++s "," ++s fmtF oy ++s " "
           ++s fmtF p1x ++s "," ++s fmtF p1y ++s " "
           ++s fmtF p2x ++s "," ++s fmtF p2y ++s "\" fill=\"" ++s color ++s "\" fill-opacity=\"0.22\" stroke=\"" ++s color ++s "\" stroke-width=\"1.2\"/>\n"
         ∷ svgCircle mx my 4.5 color "none" "stroke-width=\"1\" stroke-opacity=\"0.75\""
         ∷ [] )

svg24-GodelCTC : String
svg24-GodelCTC =
  let -- Subcritical ring r < r_c (R = 54, upright causal cones)
      subRingD  = pointsToPathD (sampleCurve 90 0.0 τF (λ φ → iso3D (54.0 *f primFloatCos φ , (54.0 *f primFloatSin φ , -45.0))))
      -- Critical null horizon r = r_c = (2/ω)ln(1+√2) (R = 102, 45° null cones)
      critRingD = pointsToPathD (sampleCurve 110 0.0 τF (λ φ → iso3D (102.0 *f primFloatCos φ , (102.0 *f primFloatSin φ , -45.0))))
      -- Supercritical Closed Timelike Curve r > r_c (R = 154, g_φφ < 0!)
      ctcRingD  = pointsToPathD (sampleCurve 160 0.0 τF (λ φ → iso3D (154.0 *f primFloatCos φ , (154.0 *f primFloatSin φ , -45.0))))
      -- Unrolled causal helix rising into coordinate time above the spacetime slice
      helixD    = pointsToPathD (sampleCurve 220 0.0 (3.5 *f πF)
                    (λ φ → iso3D (92.0 *f primFloatCos φ , (92.0 *f primFloatSin φ , -35.0 +f (16.5 *f φ)))))
      subCones  = concatStr (mapList (λ k → renderLightCone 54.0  (primNatToFloat k *f (0.5 *f πF)) 0.18 "#38bdf8") (sampleIndices 3))
      ctcCones  = concatStr (mapList (λ k → renderLightCone 154.0 (primNatToFloat k *f (0.25 *f πF)) 1.18 "#f43f5e") (sampleIndices 7))
      body = concatStr
        ( staticSubCurveSVG subRingD  "#38bdf8" "stroke-width=\"1.3\" stroke-opacity=\"0.55\""
        ∷ staticSubCurveSVG critRingD "#fbbf24" "stroke-width=\"1.6\" stroke-dasharray=\"6 4\""
        ∷ staticSubCurveSVG helixD    "#a78bfa" "stroke-width=\"1.5\" stroke-opacity=\"0.65\" stroke-dasharray=\"4 3\""
        ∷ subCones
        ∷ ctcCones
        ∷ animatedCurveSVG ctcRingD "#f43f5e" "glow-24" "5.5s"
        ∷ "<text x=\"42\" y=\"52\" fill=\"#a78bfa\" font-size=\"10.2\" font-family=\"monospace\">Unrolled causal helix (cover)</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#fbbf24\" font-size=\"10.2\" font-family=\"monospace\">Gold dashed: r = r_c = (2/ω)ln(1+√2) (g_φφ = 0)</text>\n"
        ∷ "<text x=\"42\" y=\"442\" fill=\"#f43f5e\" font-size=\"10.5\" font-weight=\"700\" font-family=\"monospace\">Crimson loop: r &gt; r_c Closed Timelike Curve (ds² &lt; 0)</text>\n"
        ∷ [] )
  in renderExhibitCard meta24-GodelCTC vol5Palette axesGrid3D body

-- ============================================================================
-- Vol. VII Exhibits (25 - 30): Beyond Erlangen
-- ============================================================================

-- #25 Helpers: Euler Binomial Acceleration of Dirichlet's Alternating η(1/2 + it) Series
-- Note: Wrap Float elements in a record `BoxF` when stored in `List`, because Agda 2.8's JS
-- runtime compiles `List._∷_ x ys` via `Array(x).concat(ys)` (which treats raw JS `Number` as length!).
private
  record BoxF : Set where
    constructor boxF
    field
      unboxF : Float
  open BoxF

  -- Euler-transform weights w_j = 2^{-64} * sum_{k>j} C(64,k), generated in ONE linear pass from the
  -- binomial recurrence p_{k+1} = p_k (64-k)/(k+1)  (avoids re-forcing lazy JS list tails).
  genEulerW : Nat → Float → Float → Float → List BoxF
  genEulerW zero    _ _ _   = []
  genEulerW (suc f) k p cum =
    let cum' = cum +f p
    in boxF (1.0 -f cum') ∷ genEulerW f (k +f 1.0) ((p *f (64.0 -f k)) /f (k +f 1.0)) cum'

  zetaEulerWeights : List BoxF
  zetaEulerWeights = genEulerW 64 0.0 (primFloatPow 0.5 64.0) 0.0
  etaSumLoop : Nat → Float → List BoxF → Float → Float → Float → Pt2
  etaSumLoop _ _    []            _ ax ay = (ax , ay)
  etaSumLoop n sign (boxF w ∷ ws) t ax ay =
    let nF  = primNatToFloat n
        amp = sign *f (w /f primFloatSqrt nF)
        φ   = t *f primFloatLog nF
    in etaSumLoop (suc n) (negF sign) ws t
         (ax +f (amp *f primFloatCos φ))
         (ay -f (amp *f primFloatSin φ))

  -- Evaluate Riemann ζ(1/2 + it) = η(1/2 + it) / (1 - 2^{1/2 - it}) in ℂ
  riemannZetaCrit : Float → Pt2
  riemannZetaCrit t =
    let (ηx , ηy) = etaSumLoop 1 1.0 zetaEulerWeights t 0.0 0.0
        rt2       = primFloatSqrt 2.0
        α         = t *f primFloatLog 2.0
        dx        = 1.0 -f (rt2 *f primFloatCos α)
        dy        = rt2 *f primFloatSin α
        denom     = (dx *f dx) +f (dy *f dy)
    in ( ((ηx *f dx) +f (ηy *f dy)) /f denom
       , ((ηy *f dx) -f (ηx *f dy)) /f denom )

  -- Polygonal Dirichlet partial-sum walk ∑_{k=1}^N k^{-1/2 - i t}
  dirichletPolyWalk : Nat → Nat → Float → Float → Float → List Pt2
  dirichletPolyWalk zero    _ _ cx cy = (cx , cy) ∷ []
  dirichletPolyWalk (suc f) n t cx cy =
    let nF = primNatToFloat n
        r  = 1.0 /f primFloatSqrt nF
        φ  = t *f primFloatLog nF
        nx = cx +f (r *f primFloatCos φ)
        ny = cy -f (r *f primFloatSin φ)
    in (cx , cy) ∷ dirichletPolyWalk f (suc n) t nx ny

svg25-RiemannZeta : String
svg25-RiemannZeta =
  let ox   = 252.0
      oy   = stageCY
      sc   = 54.0
      toZScreen : Pt2 → Pt2
      toZScreen (zx , zy) = (ox +f (sc *f zx) , oy -f (sc *f zy))
      -- Sample ζ(1/2 + it) from t = 0 to t = 31.2 across the first 4 non-trivial zeros
      nS   = 520
      dt   = 31.2 /f primNatToFloat nS
      zPts = mapList (λ k → toZScreen (riemannZetaCrit (primNatToFloat k *f dt))) (sampleIndices nS)
      zPath = pointsToPathD zPts
      -- Dirichlet partial sum ∑_{n=1}^{26} n^{-1/2 - i γ₁} at γ₁ = 14.134725
      dPts  = mapList toZScreen (dirichletPolyWalk 26 1 14.134725 0.0 0.0)
      dPath = pointsToPathD dPts
      -- Complex plane axes centered at (ox, oy) = 0 + 0i
      zGrid = concatStr
        ( svgCircle ox oy 54.0  "#1e293b" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ svgCircle ox oy 108.0 "#1e293b" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ svgCircle ox oy 162.0 "#1e293b" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ svgLine 104.0 oy 494.0 oy "#1e293b" "stroke-width=\"1.1\""
        ∷ svgLine ox 44.0 ox 412.0 "#1e293b" "stroke-width=\"1.1\""
        ∷ "<text x=\"462\" y=\"" ++s fmtF (oy -f 6.0) ++s "\" fill=\"#64748b\" font-size=\"10\" font-family=\"monospace\">Re ζ</text>\n"
        ∷ "<text x=\"" ++s fmtF (ox +f 6.0) ++s "\" y=\"56\" fill=\"#64748b\" font-size=\"10\" font-family=\"monospace\">Im ζ</text>\n"
        ∷ [] )
      -- Left vertical Critical-Line spectrum ruler (t ∈ [0, 32]) highlighting γ₁..γ₄
      tToY : Float → Float
      tToY t = 392.0 -f ((t /f 32.0) *f 324.0)
      zeroTick : Float → String → String
      zeroTick γ lbl =
        let ty = tToY γ in
        concatStr
          ( svgLine 48.0 ty 60.0 ty "#38bdf8" "stroke-width=\"1.5\""
          ∷ svgCircle 54.0 ty 3.4 "#fbbf24" "#fbbf24" "class=\"pulse-node\""
          ∷ "<text x=\"64\" y=\"" ++s fmtF (ty +f 3.5) ++s "\" fill=\"#bae6fd\" font-size=\"9.5\" font-family=\"monospace\">" ++s lbl ++s "</text>\n"
          ∷ [] )
      ruler = concatStr
        ( "<rect x=\"36\" y=\"48\" width=\"94\" height=\"358\" rx=\"8\" fill=\"#0a1020\" fill-opacity=\"0.86\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n"
        ∷ "<text x=\"44\" y=\"63\" fill=\"#fb923c\" font-size=\"9.2\" font-weight=\"700\" font-family=\"monospace\">Re(s) = 1/2</text>\n"
        ∷ svgLine 54.0 70.0 54.0 394.0 "#334155" "stroke-width=\"1.4\""
        ∷ zeroTick 14.135 "γ₁=14.13"
        ∷ zeroTick 21.022 "γ₂=21.02"
        ∷ zeroTick 25.011 "γ₃=25.01"
        ∷ zeroTick 30.425 "γ₄=30.42"
        ∷ [] )
      originZero = concatStr
        ( svgCircle ox oy 8.5 "#fbbf24" "none" "stroke-width=\"1.5\" stroke-dasharray=\"2 2\" class=\"pulse-node\""
        ∷ svgCircle ox oy 3.8 "#ffffff" "#f43f5e" "stroke-width=\"1.6\""
        ∷ "<text x=\"" ++s fmtF (ox +f 11.0) ++s "\" y=\"" ++s fmtF (oy +f 15.0) ++s "\" fill=\"#fbbf24\" font-size=\"10\" font-weight=\"700\" font-family=\"monospace\">0 = ζ(1/2+iγ_k)</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#38bdf8\" font-size=\"10.2\" font-family=\"monospace\">Orange: Euler-η ζ(1/2+it) | Cyan: Dirichlet sum at γ₁</text>\n"
        ∷ [] )
  in renderExhibitCard meta25-RiemannZeta vol7Palette zGrid
       (staticSubCurveSVG dPath "#38bdf8" "stroke-width=\"1.4\" stroke-opacity=\"0.78\" stroke-dasharray=\"4 2\""
        ++s animatedCurveSVG zPath "#fb923c" "glow-25" "9s"
        ++s originZero
        ++s ruler)

-- #26 Helpers: Berry-Goldberg Curlicue Incomplete Gauss-Sum Fractal (τ = φ)
private
  mod2F : Float → Float
  mod2F u with primFloatRound (u *f 0.5)
  ... | just q  = u -f (2.0 *f primIntToFloat q)
  ... | nothing = u

  curlicueWalk : Nat → Nat → Float → Float → Float → List Pt2
  curlicueWalk zero    _ _ cx cy = (cx , cy) ∷ []
  curlicueWalk (suc f) n τ cx cy =
    let nF  = primNatToFloat n
        φ   = πF *f mod2F (τ *f (nF *f nF))
        nx  = cx +f primFloatCos φ
        ny  = cy +f primFloatSin φ
    in (cx , cy) ∷ curlicueWalk f (suc n) τ nx ny

  minF : Float → Float → Float
  minF a b = if a <f b then a else b

  maxF : Float → Float → Float
  maxF a b = if a <f b then b else a

  bboxLoop : List Pt2 → Float → Float → Float → Float → (Pt2 × Pt2)
  bboxLoop []              x₀ x₁ y₀ y₁ = ((x₀ , x₁) , (y₀ , y₁))
  bboxLoop ((x , y) ∷ pts) x₀ x₁ y₀ y₁ =
    bboxLoop pts (minF x x₀) (maxF x x₁) (minF y y₀) (maxF y y₁)

  fitToStage : Float → List Pt2 → List Pt2
  fitToStage _        []              = []
  fitToStage halfSpan ((x₀ , y₀) ∷ r) =
    let ((minX , maxX) , (minY , maxY)) = bboxLoop r x₀ x₀ y₀ y₀
        midX = 0.5 *f (minX +f maxX)
        midY = 0.5 *f (minY +f maxY)
        dx   = maxF 1.0 (maxX -f minX)
        dy   = maxF 1.0 (maxY -f minY)
        span = maxF dx dy
        sc   = (2.0 *f halfSpan) /f span
    in mapList (λ p → toScreen ((fst p -f midX) *f sc , (snd p -f midY) *f sc)) ((x₀ , y₀) ∷ r)

svg26-Curlicue : String
svg26-Curlicue =
  let rawPts = curlicueWalk 920 0 φF 0.0 0.0
      scrPts = fitToStage 166.0 rawPts
      pathD  = pointsToPathD scrPts
      lbl    = "<text x=\"42\" y=\"440\" fill=\"#fb923c\" font-size=\"10.3\" font-family=\"monospace\">τ = φ = (1+√5)/2 (920 unit steps, Δφ_n = πφ(2n+1))</text>\n"
  in renderExhibitCard meta26-Curlicue vol7Palette polarGrid2D
       (animatedCurveSVG pathD "#fb923c" "glow-26" "10s" ++s lbl)

-- #27: Sacks Prime Spiral (Robert Sacks 2003)
private
  sacksPt : Float → Float → Pt2
  sacksPt sc u =
    let r = primFloatSqrt u
        θ = τF *f r
    in polarPt (sc *f r) θ

  sacksNodes : Nat → Nat → Float → String
  sacksNodes zero    _ _  = ""
  sacksNodes (suc f) n sc =
    let (sx , sy) = toScreen (sacksPt sc (primNatToFloat n))
        dot = if isPrimeNat n
              then svgCircle sx sy 3.6 "#fb923c" "#fbbf24" "stroke-width=\"1.1\" class=\"pulse-node\""
              else svgCircle sx sy 1.35 "#334155" "#334155" "fill-opacity=\"0.65\""
    in dot ++s sacksNodes f (suc n) sc

  sacksSquareTicks : Nat → Nat → Float → String
  sacksSquareTicks zero    _ _  = ""
  sacksSquareTicks (suc f) k sc =
    let sx = stageCX +f (sc *f primNatToFloat k)
        sy = stageCY
    in svgCircle sx sy 4.2 "#38bdf8" "none" "stroke-width=\"1.5\""
       ++s sacksSquareTicks f (suc k) sc

svg27-Sacks : String
svg27-Sacks =
  let sc       = 9.8
      -- Continuous Archimedean-Fermat spiral carrier u ∈ [0, 324] (18² = 324)
      carrierD = pointsToPathD (sampleCurve 520 0.0 324.0 (sacksPt sc))
      -- Smooth Euler prime-generating polynomial arc f(t) = t² + t + 41 (t ∈ [0, 16])
      eulerArc = pointsToPathD (sampleCurve 160 0.0 16.0 (λ t → sacksPt sc ((t *f t) +f t +f 41.0)))
      posAxis  = svgLine stageCX stageCY (stageCX +f 184.0) stageCY "#38bdf8" "stroke-width=\"1.6\" stroke-dasharray=\"5 3\""
      squares  = sacksSquareTicks 18 1 sc
      nodes    = sacksNodes 324 1 sc
      lbl      = concatStr
        ( "<text x=\"42\" y=\"424\" fill=\"#38bdf8\" font-size=\"10.1\" font-family=\"monospace\">Cyan rings on +x ray: perfect squares 1², 2², …, 18²</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#fb923c\" font-size=\"10.3\" font-family=\"monospace\">Gold pulses: isPrimeNat | Arc: Euler n² + n + 41</text>\n"
        ∷ [] )
  in renderExhibitCard meta27-Sacks vol7Palette ""
       (staticSubCurveSVG carrierD "#162033" "stroke-width=\"1.1\""
        ++s posAxis
        ++s animatedCurveSVG eulerArc "#38bdf8" "glow-27" "7s"
        ++s squares
        ++s nodes
        ++s lbl)

-- #28: Poincare-Bendixson Limit-Cycle Spiral (Stuart-Landau Oscillator)
svg28-LimitCycle : String
svg28-LimitCycle =
  let R* = 114.0
      -- Exact analytical solution of dr/dt = r(1 - r²), dθ/dt = ω for normalized radius u = r/√μ:
      -- u(t) = u₀ / √(u₀² + (1 - u₀²) exp(-2 μ t))
      slOrbit : Float → Float → Float → Float → Pt2
      slOrbit u₀ μ ω t =
        let u0Sq = u₀ *f u₀
            den  = primFloatSqrt (u0Sq +f ((1.0 -f u0Sq) *f primFloatExp (negF (2.0 *f (μ *f t)))))
            r    = R* *f (u₀ /f den)
        in polarPt r (ω *f t)
      innerD = pointsToPathD (sampleCurve 380 0.0 (7.5 *f πF) (slOrbit 0.11 0.16 1.0))
      outerD = pointsToPathD (sampleCurve 360 0.0 (6.5 *f πF) (slOrbit 1.54 0.22 1.0))
      cycleD = pointsToPathD (sampleCurve 180 0.0 τF (λ θ → polarPt R* θ))
      origin = svgCircle stageCX stageCY 4.2 "#f43f5e" "#070b15" "stroke-width=\"2\""
      lbl    = concatStr
        ( "<text x=\"42\" y=\"424\" fill=\"#94a3b8\" font-size=\"10.1\" font-family=\"monospace\">Cyan (r₀ &lt; √μ) spirals out | Violet (r₀ &gt; √μ) spirals in</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#fb923c\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Limit cycle r_* = √μ attractor (dr/dt = r(μ - r²))</text>\n"
        ∷ [] )
  in renderExhibitCard meta28-LimitCycle vol7Palette polarGrid2D
       (staticSubCurveSVG innerD "#38bdf8" "stroke-width=\"1.8\" stroke-opacity=\"0.85\" stroke-dasharray=\"5 3\""
        ++s staticSubCurveSVG outerD "#a78bfa" "stroke-width=\"1.8\" stroke-opacity=\"0.85\" stroke-dasharray=\"5 3\""
        ++s animatedCurveSVG cycleD "#fb923c" "glow-28" "5.5s"
        ++s origin
        ++s lbl)

-- #29: Kerr Rotating Black Hole Ergosphere & Frame-Dragging (a/M = 0.95)
svg29-Kerr : String
svg29-Kerr =
  let -- Normalized units M = 1, spin a = 0.95 ⇒ r_+ = 1 + √(1 - 0.95²) ≈ 1.31225, r_E(π/2) = 2.0
      sc  = 64.0
      a   = 0.95
      r₊  = 1.0 +f primFloatSqrt (1.0 -f (a *f a))
      rE : Float → Float
      rE θ =
        let c = primFloatCos θ in
        1.0 +f primFloatSqrt (1.0 -f ((a *f a) *f (c *f c)))
      -- Event horizon r = r_+ wireframe (equator + 2 meridians)
      horEq  = pointsToPathD (sampleCurve 100 0.0 τF
                 (λ φ → iso3D ((sc *f r₊) *f primFloatCos φ , ((sc *f r₊) *f primFloatSin φ , 0.0))))
      horM1  = pointsToPathD (sampleCurve 100 0.0 τF
                 (λ θ → iso3D ((sc *f r₊) *f primFloatSin θ , (0.0 , (sc *f r₊) *f primFloatCos θ))))
      -- Oblate Ergosphere static-limit surface r_E(θ) (touches horizon at poles θ=0,π; bulges to 2M at equator!)
      ergEq  = pointsToPathD (sampleCurve 120 0.0 τF
                 (λ φ → iso3D ((sc *f 2.0) *f primFloatCos φ , ((sc *f 2.0) *f primFloatSin φ , 0.0))))
      ergM1  = pointsToPathD (sampleCurve 140 0.0 τF
                 (λ θ →
                   let ρ = sc *f rE θ in
                   iso3D (ρ *f primFloatSin θ , (0.0 , ρ *f primFloatCos θ))))
      ergM2  = pointsToPathD (sampleCurve 140 0.0 τF
                 (λ θ →
                   let ρ = sc *f rE θ in
                   iso3D (0.0 , (ρ *f primFloatSin θ , ρ *f primFloatCos θ))))
      -- Frame-dragged infall trajectory: approaches retrograde from outside r_E, then gets forced
      -- into rapid prograde co-rotation inside r_+ < r < r_E where g_tt > 0!
      draggedPt : Float → Pt2
      draggedPt s =
        let r = r₊ +f (0.06 +f (1.55 *f primFloatExp (negF (0.34 *f s))))
            -- Azimuthal angle reverses from slight retrograde (-0.45 s) to rapid prograde frame-dragging
            φ = -0.7 +f ((negF 0.35 *f s) +f (0.28 *f (s *f s)))
            z = 26.0 *f primFloatExp (negF (0.28 *f s)) *f primFloatCos (0.9 *f s)
        in iso3D ((sc *f r) *f primFloatCos φ , ((sc *f r) *f primFloatSin φ , z))
      dragD = pointsToPathD (sampleCurve 380 0.0 7.6 draggedPt)
      body  = concatStr
        ( staticSubCurveSVG ergM1 "#38bdf8" "stroke-width=\"1.2\" stroke-opacity=\"0.5\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG ergM2 "#38bdf8" "stroke-width=\"1.2\" stroke-opacity=\"0.5\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG ergEq "#38bdf8" "stroke-width=\"1.7\" stroke-opacity=\"0.82\" stroke-dasharray=\"6 3\""
        ∷ staticSubCurveSVG horM1 "#f43f5e" "stroke-width=\"1.3\" stroke-opacity=\"0.72\""
        ∷ staticSubCurveSVG horEq "#f43f5e" "stroke-width=\"2.0\" stroke-opacity=\"0.92\""
        ∷ animatedCurveSVG dragD "#fb923c" "glow-29" "7.5s"
        ∷ "<text x=\"42\" y=\"52\" fill=\"#38bdf8\" font-size=\"10.1\" font-family=\"monospace\">Cyan oblate shell: Static Limit r_E(θ) (g_tt = 0)</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#f43f5e\" font-size=\"10.1\" font-family=\"monospace\">Crimson core: Event Horizon r_+ = M + √(M² - a²)</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#fb923c\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Ergosphere r_+ &lt; r &lt; r_E: g_tt &gt; 0 forces co-rotation</text>\n"
        ∷ [] )
  in renderExhibitCard meta29-Kerr vol7Palette axesGrid3D body

-- #30: Beltrami Helical Flow (Arnold-Beltrami-Childress 3D RK4 Streamlines)
private
  add3F : Pt3 → Pt3 → Pt3
  add3F (x₁ , (y₁ , z₁)) (x₂ , (y₂ , z₂)) = (x₁ +f x₂ , (y₁ +f y₂ , z₁ +f z₂))

  scale3F : Float → Pt3 → Pt3
  scale3F c (x , (y , z)) = (c *f x , (c *f y , c *f z))

  abcFieldF : Float → Float → Float → Pt3 → Pt3
  abcFieldF A B C (x , (y , z)) =
    ( (A *f primFloatSin z) +f (C *f primFloatCos y)
    , ( (B *f primFloatSin x) +f (A *f primFloatCos z)
      , (C *f primFloatSin y) +f (B *f primFloatCos x) ) )

  -- Wrap ℝ³ coordinates smoothly into a toroidal helical tube in ℝ³ for closed-domain visualization:
  -- maps (x, y, z) ∈ 𝕋³ = (ℝ/2πℤ)³ onto a 3D twisted toroidal domain so chaotic ABC streamlines
  -- remain bounded while exhibiting full 3D Beltrami helical linking!
  torusEmbedABC : Pt3 → Pt2
  torusEmbedABC (x , (y , z)) =
    let RMajor = 104.0 +f (38.0 *f primFloatCos y)
        px     = RMajor *f primFloatCos x
        py     = RMajor *f primFloatSin x
        pz     = (38.0 *f primFloatSin y) +f (44.0 *f primFloatSin z)
    in toScreen (iso3D (px , (py , pz)))

  -- Each RK4 stage is a separate function so every intermediate vector is passed as an
  -- evaluated argument (the JS backend inlines `let`s, which would cause exponential blow-up).
  rk4Combine : Float → Pt3 → Pt3 → Pt3 → Pt3 → Pt3 → Pt3
  rk4Combine h p k₁ k₂ k₃ k₄ =
    add3F p (scale3F (h /f 6.0)
      (add3F k₁ (add3F (scale3F 2.0 k₂) (add3F (scale3F 2.0 k₃) k₄))))

  rk4Stage4 : Float → Float → Float → Float → Pt3 → Pt3 → Pt3 → Pt3 → Pt3
  rk4Stage4 A B C h p k₁ k₂ k₃ =
    rk4Combine h p k₁ k₂ k₃ (abcFieldF A B C (add3F p (scale3F h k₃)))

  rk4Stage3 : Float → Float → Float → Float → Pt3 → Pt3 → Pt3 → Pt3
  rk4Stage3 A B C h p k₁ k₂ =
    rk4Stage4 A B C h p k₁ k₂ (abcFieldF A B C (add3F p (scale3F (0.5 *f h) k₂)))

  rk4Stage2 : Float → Float → Float → Float → Pt3 → Pt3 → Pt3
  rk4Stage2 A B C h p k₁ =
    rk4Stage3 A B C h p k₁ (abcFieldF A B C (add3F p (scale3F (0.5 *f h) k₁)))

  rk4StepABC : Float → Float → Float → Float → Pt3 → Pt3
  rk4StepABC A B C h p = rk4Stage2 A B C h p (abcFieldF A B C p)

  rk4TraceABC : Nat → Float → Float → Float → Float → Pt3 → List Pt2
  rk4TraceABC zero    _ _ _ _ p = torusEmbedABC p ∷ []
  rk4TraceABC (suc n) A B C h p =
    torusEmbedABC p ∷ rk4TraceABC n A B C h (rk4StepABC A B C h p)

svg30-Beltrami : String
svg30-Beltrami =
  let dMain = pointsToPathD (rk4TraceABC 420 1.0 0.82 0.62 0.085 (0.4 , (1.1 , 0.2)))
      dSub1 = pointsToPathD (rk4TraceABC 320 1.0 0.82 0.62 0.085 (2.2 , (0.3 , 1.7)))
      dSub2 = pointsToPathD (rk4TraceABC 280 1.0 0.82 0.62 0.085 (1.0 , (2.5 , 3.1)))
      body  = concatStr
        ( staticSubCurveSVG dSub1 "#38bdf8" "stroke-width=\"1.4\" stroke-opacity=\"0.62\""
        ∷ staticSubCurveSVG dSub2 "#a78bfa" "stroke-width=\"1.3\" stroke-opacity=\"0.5\""
        ∷ animatedCurveSVG dMain "#fb923c" "glow-30" "8.5s"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#38bdf8\" font-size=\"10.1\" font-family=\"monospace\">𝕋³ RK4 streamlines of u = (A sin z+C cos y, …)</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#fb923c\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Beltrami eigenfield: ∇·u = 0 &amp; ∇×u = u (ω ∥ u)</text>\n"
        ∷ [] )
  in renderExhibitCard meta30-Beltrami vol7Palette axesGrid3D body

-- ============================================================================
-- Vol. VI Unifying Theorem-Wing Dynamic SVGs (Theorem Sets V & VI)
-- ============================================================================

private
  drawArrowCoords : Float → Float → Float → Float → String → String
  drawArrowCoords x₁ y₁ x₂ y₂ color =
    let dx  = x₂ -f x₁
        dy  = y₂ -f y₁
        len = primFloatSqrt ((dx *f dx) +f (dy *f dy))
    in if len <f 1.0 then ""
       else
         let ux  = dx /f len
             uy  = dy /f len
             px  = negF uy
             py  = ux
             bx  = x₂ -f (7.5 *f ux)
             by  = y₂ -f (7.5 *f uy)
             w1x = bx +f (3.6 *f px)
             w1y = by +f (3.6 *f py)
             w2x = bx -f (3.6 *f px)
             w2y = by -f (3.6 *f py)
         in svgLine x₁ y₁ x₂ y₂ color "stroke-width=\"1.9\" stroke-linecap=\"round\""
            ++s "<polygon points=\"" ++s fmtF x₂ ++s "," ++s fmtF y₂ ++s " "
            ++s fmtF w1x ++s "," ++s fmtF w1y ++s " "
            ++s fmtF w2x ++s "," ++s fmtF w2y ++s "\" fill=\"" ++s color ++s "\"/>\n"

  drawArrow3D : Pt3 → Pt3 → String → String
  drawArrow3D p₁ p₂ color =
    let s₁ = toScreen (iso3D p₁)
        s₂ = toScreen (iso3D p₂)
    in drawArrowCoords (fst s₁) (snd s₁) (fst s₂) (snd s₂) color

-- Theorem Set V: Emmy Noether's 3D Helical Waveguide & Sliding Killing Vector Field
svgV-NoetherHelical : String
svgV-NoetherHelical =
  let R   = 96.0
      h   = 13.5
      t₀  = negF (3.2 *f πF)
      t₁  = 3.2 *f πF
      helix3D : Float → Pt3
      helix3D t = (R *f primFloatCos t , (R *f primFloatSin t , h *f t))
      -- Helical waveguide envelope rails & cross-section rings
      railOuter = pointsToPathD (sampleCurve 240 t₀ t₁
                    (λ t → iso3D ((R +f 16.0) *f primFloatCos t , ((R +f 16.0) *f primFloatSin t , h *f t))))
      railInner = pointsToPathD (sampleCurve 240 t₀ t₁
                    (λ t → iso3D ((R -f 16.0) *f primFloatCos t , ((R -f 16.0) *f primFloatSin t , h *f t))))
      ringAt : Float → String
      ringAt zc =
        let dRing = pointsToPathD (sampleCurve 72 0.0 τF
                      (λ φ → iso3D (R *f primFloatCos φ , (R *f primFloatSin φ , zc))))
        in staticSubCurveSVG dRing "#1e3a5f" "stroke-width=\"1.1\" stroke-dasharray=\"3 3\""
      -- Perturbed waveguide orbit (R(t) oscillates radially while K_h = J_z + h P_z stays conserved!)
      wobbleD = pointsToPathD (sampleCurve 320 t₀ t₁
                  (λ t →
                    let rw = R +f (14.0 *f primFloatSin (3.0 *f t))
                    in iso3D (rw *f primFloatCos t , (rw *f primFloatSin t , h *f t))))
      -- Primary helical particle trajectory
      mainD   = pointsToPathD (sampleCurve 320 t₀ t₁ (λ t → iso3D (helix3D t)))
      -- Ambient Screw Killing Vector Field arrows ξ_h = (-y, x, h) = ∂_φ + h ∂_z
      killingArrowAt : Nat → String
      killingArrowAt k =
        let t   = t₀ +f ((primNatToFloat k /f 9.0) *f (t₁ -f t₀))
            x   = R *f primFloatCos t
            y   = R *f primFloatSin t
            z   = h *f t
            -- Scaled tangent vector ξ_h = (-R sin t, R cos t, h) * 0.36
            tx  = x -f (0.36 *f y)
            ty  = y +f (0.36 *f x)
            tz  = z +f (0.36 *f h *f 1.8)
        in drawArrow3D (x , (y , z)) (tx , (ty , tz)) "#38bdf8"
      killingField = concatStr (mapList killingArrowAt (sampleIndices 9))
      -- Live sliding Killing vector arrow riding along the helical trajectory via rotate="auto"
      slidingKilling = concatStr
        ( "<g filter=\"url(#glow-V)\">\n"
        ∷ "  <line x1=\"0\" y1=\"0\" x2=\"30\" y2=\"0\" stroke=\"#38bdf8\" stroke-width=\"2.8\" stroke-linecap=\"round\"/>\n"
        ∷ "  <polygon points=\"35,0 25,-4.8 25,4.8\" fill=\"#38bdf8\"/>\n"
        ∷ "  <circle cx=\"0\" cy=\"0\" r=\"4.6\" fill=\"#ffffff\" stroke=\"#fbbf24\" stroke-width=\"2.2\"/>\n"
        ∷ "  <animateMotion dur=\"6.8s\" repeatCount=\"indefinite\" rotate=\"auto\" path=\"" ++s mainD ++s "\"/>\n"
        ∷ "</g>\n"
        ∷ [] )
      body = concatStr
        ( ringAt -120.0 ∷ ringAt -60.0 ∷ ringAt 0.0 ∷ ringAt 60.0 ∷ ringAt 120.0
        ∷ staticSubCurveSVG railOuter "#1e293b" "stroke-width=\"1.1\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG railInner "#1e293b" "stroke-width=\"1.1\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG wobbleD "#a78bfa" "stroke-width=\"1.5\" stroke-opacity=\"0.68\" stroke-dasharray=\"5 3\""
        ∷ killingField
        ∷ animatedCurveSVG mainD "#fbbf24" "glow-V" "6.8s"
        ∷ slidingKilling
        ∷ "<text x=\"42\" y=\"52\" fill=\"#38bdf8\" font-size=\"10.1\" font-family=\"monospace\">Cyan arrows: Screw Killing vector ξ_h = ∂_φ + h ∂_z</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#a78bfa\" font-size=\"10.0\" font-family=\"monospace\">Violet wave: radial perturbation inside helical waveguide</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#fbbf24\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Noether invariant: K_h = J_z + h P_z = const (dK_h/dt = 0)</text>\n"
        ∷ [] )
  in renderExhibitCard metaV-Noether vol6Palette axesGrid3D body

-- Theorem Set VI: Poincare-Thurston Heisenberg Nil Non-Abelian Helical Staircase
private
  -- Sample linear segment between two 3D points for smooth animateMotion parameterization
  seg3DPts : Nat → Pt3 → Pt3 → List Pt2
  seg3DPts steps (x₁ , (y₁ , z₁)) (x₂ , (y₂ , z₂)) =
    let nF = primNatToFloat steps in
    mapList
      (λ k →
        let s = primNatToFloat k /f nF
            x = x₁ +f (s *f (x₂ -f x₁))
            y = y₁ +f (s *f (y₂ -f y₁))
            z = z₁ +f (s *f (z₂ -f z₁))
        in toScreen (iso3D (x , (y , z))))
      (sampleIndices steps)

  -- One 4-leg Heisenberg Nil commutator turn [X(u), Y(v)]_Nil = Z(Δz) from height z₀ to z₀ + Δz:
  -- Leg 1 (+X): (x₀, y₀, z₀) → (x₁, y₀, z₀)
  -- Leg 2 (+Y, contact tilt dz = x dy): (x₁, y₀, z₀) → (x₁, y₁, z₀ + Δz)
  -- Leg 3 (-X): (x₁, y₁, z₀ + Δz) → (x₀, y₁, z₀ + Δz)
  -- Leg 4 (-Y): (x₀, y₁, z₀ + Δz) → (x₀, y₀, z₀ + Δz)  [climbs Δz = u·v above start!]
  nilTurnPts : Float → Float → Float → Float → Float → Float → List Pt2
  nilTurnPts x₀ x₁ y₀ y₁ z₀ Δz =
    let z₁ = z₀ +f Δz
        pA = (x₀ , (y₀ , z₀))
        pB = (x₁ , (y₀ , z₀))
        pC = (x₁ , (y₁ , z₁))
        pD = (x₀ , (y₁ , z₁))
        pE = (x₀ , (y₀ , z₁))
    in seg3DPts 28 pA pB ++ seg3DPts 28 pB pC ++ seg3DPts 28 pC pD ++ seg3DPts 28 pD pE

svgVI-ThurstonNil : String
svgVI-ThurstonNil =
  let x₀    = -48.0
      x₁    = 66.0
      y₀    = -44.0
      y₁    = 62.0
      zBase = -132.0
      z₀    = -82.0
      Δz    = 62.0
      z₁    = z₀ +f Δz
      z₂    = z₁ +f Δz
      z₃    = z₂ +f Δz
      -- Shaded closed horizontal rectangle [0, u] × [0, v] in the base (x, y)-plane
      bA    = toScreen (iso3D (x₀ , (y₀ , zBase)))
      bB    = toScreen (iso3D (x₁ , (y₀ , zBase)))
      bC    = toScreen (iso3D (x₁ , (y₁ , zBase)))
      bD    = toScreen (iso3D (x₀ , (y₁ , zBase)))
      basePoly = "<polygon points=\""
                 ++s fmtF (fst bA) ++s "," ++s fmtF (snd bA) ++s " "
                 ++s fmtF (fst bB) ++s "," ++s fmtF (snd bB) ++s " "
                 ++s fmtF (fst bC) ++s "," ++s fmtF (snd bC) ++s " "
                 ++s fmtF (fst bD) ++s "," ++s fmtF (snd bD)
                 ++s "\" fill=\"#38bdf8\" fill-opacity=\"0.12\" stroke=\"#38bdf8\" stroke-width=\"1.5\" stroke-dasharray=\"5 3\"/>\n"
      -- Vertical projection drop-lines from 3D staircase corners to the closed base rectangle
      sB₀   = toScreen (iso3D (x₁ , (y₀ , z₀)))
      sC₁   = toScreen (iso3D (x₁ , (y₁ , z₁)))
      sD₁   = toScreen (iso3D (x₀ , (y₁ , z₁)))
      drops = concatStr
        ( svgLine (fst bB) (snd bB) (fst sB₀) (snd sB₀) "#1e3a5f" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ svgLine (fst bC) (snd bC) (fst sC₁) (snd sC₁) "#1e3a5f" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ svgLine (fst bD) (snd bD) (fst sD₁) (snd sD₁) "#1e3a5f" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ [] )
      -- Central vertical fiber axis Z = {(0, 0, z)} above base origin (x₀, y₀)
      fBot  = toScreen (iso3D (x₀ , (y₀ , zBase -f 8.0)))
      fTop  = toScreen (iso3D (x₀ , (y₀ , z₃ +f 18.0)))
      fiberAxis = svgLine (fst fBot) (snd fBot) (fst fTop) (snd fTop) "#475569" "stroke-width=\"1.6\" stroke-dasharray=\"4 3\""
      -- Staircase horizontal/tilted treads radiating from the central Z-fiber
      tread : Float → Pt3 → String
      tread zf corner =
        let c0 = toScreen (iso3D (x₀ , (y₀ , zf)))
            c1 = toScreen (iso3D corner)
        in svgLine (fst c0) (snd c0) (fst c1) (snd c1) "#334155" "stroke-width=\"1.1\" stroke-opacity=\"0.7\""
      treads = concatStr
        ( tread z₀ (x₁ , (y₀ , z₀))
        ∷ tread (z₀ +f (0.5 *f Δz)) (x₁ , (0.5 *f (y₀ +f y₁) , z₀ +f (0.5 *f Δz)))
        ∷ tread z₁ (x₁ , (y₁ , z₁))
        ∷ tread z₁ (x₀ , (y₁ , z₁))
        ∷ tread (z₁ +f (0.5 *f Δz)) (x₁ , (0.5 *f (y₀ +f y₁) , z₁ +f (0.5 *f Δz)))
        ∷ tread z₂ (x₁ , (y₁ , z₂))
        ∷ tread (z₂ +f (0.5 *f Δz)) (x₁ , (0.5 *f (y₀ +f y₁) , z₂ +f (0.5 *f Δz)))
        ∷ tread z₃ (x₁ , (y₁ , z₃))
        ∷ [] )
      -- 3 stacked turns of the Nil helical staircase
      turn1D = pointsToPathD (nilTurnPts x₀ x₁ y₀ y₁ z₀ Δz)
      turn2D = pointsToPathD (nilTurnPts x₀ x₁ y₀ y₁ z₁ Δz)
      turn3D = pointsToPathD (nilTurnPts x₀ x₁ y₀ y₁ z₂ Δz)
      -- Vertical holonomy jump arrow Z(u·v) on the central fiber from z₀ to z₁ (and nodes at z₀..z₃)
      holArrow = drawArrow3D (x₀ , (y₀ , z₀)) (x₀ , (y₀ , z₁)) "#f43f5e"
      n0 = toScreen (iso3D (x₀ , (y₀ , z₀)))
      n1 = toScreen (iso3D (x₀ , (y₀ , z₁)))
      n2 = toScreen (iso3D (x₀ , (y₀ , z₂)))
      n3 = toScreen (iso3D (x₀ , (y₀ , z₃)))
      fiberNodes = concatStr
        ( svgCircle (fst n0) (snd n0) 4.0 "#fbbf24" "#070b15" "stroke-width=\"2\""
        ∷ svgCircle (fst n1) (snd n1) 4.4 "#f43f5e" "#f43f5e" "class=\"pulse-node\""
        ∷ svgCircle (fst n2) (snd n2) 3.4 "#a78bfa" "#070b15" "stroke-width=\"1.6\""
        ∷ svgCircle (fst n3) (snd n3) 3.4 "#a78bfa" "#070b15" "stroke-width=\"1.6\""
        ∷ "<text x=\"" ++s fmtF (fst n1 -f 66.0) ++s "\" y=\"" ++s fmtF (0.5 *f (snd n0 +f snd n1) +f 4.0) ++s "\" fill=\"#f43f5e\" font-size=\"10.5\" font-weight=\"700\" font-family=\"monospace\">Δz = u·v</text>\n"
        ∷ [] )
      body = concatStr
        ( basePoly
        ∷ drops
        ∷ fiberAxis
        ∷ treads
        ∷ staticSubCurveSVG turn2D "#a78bfa" "stroke-width=\"1.8\" stroke-opacity=\"0.78\""
        ∷ staticSubCurveSVG turn3D "#a78bfa" "stroke-width=\"1.5\" stroke-opacity=\"0.55\" stroke-dasharray=\"4 3\""
        ∷ animatedCurveSVG turn1D "#fbbf24" "glow-VI" "7s"
        ∷ holArrow
        ∷ fiberNodes
        ∷ "<text x=\"42\" y=\"52\" fill=\"#a78bfa\" font-size=\"10.1\" font-family=\"monospace\">3-turn non-abelian Nil staircase climbing central Z-fiber</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#38bdf8\" font-size=\"10.0\" font-family=\"monospace\">Cyan base loop: closed horizontal rectangle [0,u] × [0,v]</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#fbbf24\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">[X(u), Y(v)]_Nil = Z(u·v) (vertical holonomy pitch u·v)</text>\n"
        ∷ [] )
  in renderExhibitCard metaVI-ThurstonNil vol6Palette axesGrid3D body

-- ============================================================================
-- Vol. VIII Exhibits (31 - 33): Arithmetic & Non-Archimedean Horizons
-- ============================================================================

-- #31: Klein Sails on ℤ² (Top) & Caroline Series's Hyperbolic Farey Cutting Geodesic (Bottom)
private
  -- Convert lattice point (q, p) ∈ ℤ² to top-panel screen coordinates
  kleinLatPt : Float → Float → Pt2
  kleinLatPt q p = (58.0 +f (q *f 45.0) , 206.0 -f (p *f 12.2))

  kleinGridCol : Nat → Nat → String
  kleinGridCol _ zero    = ""
  kleinGridCol q (suc p) =
    let pt = kleinLatPt (primNatToFloat q) (primNatToFloat p) in
    svgCircle (fst pt) (snd pt) 1.35 "#334155" "#334155" "fill-opacity=\"0.75\""
    ++s kleinGridCol q p

  kleinGridCols : Nat → String
  kleinGridCols zero    = kleinGridCol 0 14
  kleinGridCols (suc q) = kleinGridCol (suc q) 14 ++s kleinGridCols q

  -- Exact Beltrami-Klein chord → conformal Poincaré disk geodesic point
  -- Centered at (dcx, dcy) with disk radius rd: zero trig singularities!
  poincareChordPt : Float → Float → Float → Float → Float → Float → Pt2
  poincareChordPt dcx dcy rd α β s =
    let kx  = ((1.0 -f s) *f primFloatCos α) +f (s *f primFloatCos β)
        ky  = ((1.0 -f s) *f primFloatSin α) +f (s *f primFloatSin β)
        r2  = (kx *f kx) +f (ky *f ky)
        rem = if 1.0 <f r2 then 0.0 else (1.0 -f r2)
        den = 1.0 +f primFloatSqrt rem
    in (dcx +f (rd *f (kx /f den)) , dcy -f (rd *f (ky /f den)))

  poincareGeodesicD : Float → Float → Float → Float → Float → String
  poincareGeodesicD dcx dcy rd α β =
    pointsToPathD
      (mapList (λ k → poincareChordPt dcx dcy rd α β (primNatToFloat k /f 36.0))
               (sampleIndices 36))

svg31-KleinSails : String
svg31-KleinSails =
  let -- Top Panel: ℤ² lattice, golden ray y = φ x, Lower Sail (even) & Upper Sail (odd)
      p00 = kleinLatPt 0.0 0.0
      pRay = kleinLatPt 8.5 (8.5 *f φF)
      -- Lower Klein Sail: (1,0) → (1,1) → (2,3) → (5,8)
      l0 = kleinLatPt 1.0 0.0
      l1 = kleinLatPt 1.0 1.0
      l2 = kleinLatPt 2.0 3.0
      l3 = kleinLatPt 5.0 8.0
      lEnd = kleinLatPt 8.5 0.0
      lowerPoly = "<polygon points=\""
                  ++s fmtF (fst l0) ++s "," ++s fmtF (snd l0) ++s " "
                  ++s fmtF (fst l1) ++s "," ++s fmtF (snd l1) ++s " "
                  ++s fmtF (fst l2) ++s "," ++s fmtF (snd l2) ++s " "
                  ++s fmtF (fst l3) ++s "," ++s fmtF (snd l3) ++s " "
                  ++s fmtF (fst lEnd) ++s "," ++s fmtF (snd lEnd)
                  ++s "\" fill=\"#14b8a6\" fill-opacity=\"0.14\" stroke=\"none\"/>\n"
      lowerSailD = pointsToPathD (l0 ∷ l1 ∷ l2 ∷ l3 ∷ [])
      -- Upper Klein Sail: (0,1) → (1,2) → (3,5) → (8,13)
      u0 = kleinLatPt 0.0 1.0
      u1 = kleinLatPt 1.0 2.0
      u2 = kleinLatPt 3.0 5.0
      u3 = kleinLatPt 8.0 13.0
      uEnd = kleinLatPt 0.0 13.5
      upperPoly = "<polygon points=\""
                  ++s fmtF (fst u0) ++s "," ++s fmtF (snd u0) ++s " "
                  ++s fmtF (fst u1) ++s "," ++s fmtF (snd u1) ++s " "
                  ++s fmtF (fst u2) ++s "," ++s fmtF (snd u2) ++s " "
                  ++s fmtF (fst u3) ++s "," ++s fmtF (snd u3) ++s " "
                  ++s fmtF (fst uEnd) ++s "," ++s fmtF (snd uEnd)
                  ++s "\" fill=\"#38bdf8\" fill-opacity=\"0.13\" stroke=\"none\"/>\n"
      upperSailD = pointsToPathD (u0 ∷ u1 ∷ u2 ∷ u3 ∷ [])
      -- Alternating convergent zig-zag (1,1) → (1,2) → (2,3) → (3,5) → (5,8) → (8,13)
      altZigD = pointsToPathD (l1 ∷ u1 ∷ l2 ∷ u2 ∷ l3 ∷ u3 ∷ [])
      sailDots = concatStr
        ( svgCircle (fst l1) (snd l1) 3.4 "#14b8a6" "#070b15" "stroke-width=\"1.8\""
        ∷ svgCircle (fst l2) (snd l2) 3.4 "#14b8a6" "#070b15" "stroke-width=\"1.8\""
        ∷ svgCircle (fst l3) (snd l3) 3.8 "#14b8a6" "#14b8a6" "class=\"pulse-node\""
        ∷ svgCircle (fst u1) (snd u1) 3.4 "#38bdf8" "#070b15" "stroke-width=\"1.8\""
        ∷ svgCircle (fst u2) (snd u2) 3.4 "#38bdf8" "#070b15" "stroke-width=\"1.8\""
        ∷ svgCircle (fst u3) (snd u3) 3.8 "#38bdf8" "#38bdf8" "class=\"pulse-node\""
        ∷ [] )
      -- Bottom Panel: Poincaré Hyperbolic Disk ℍ² with Farey Tessellation & Cutting Geodesic
      dcx = 266.0
      dcy = 330.0
      rd  = 82.0
      -- Cusp angles around ∂𝔻²: ∞ (π/2), 0 (-π/2), 1 (0), 2 (0.48), 3/2 (0.26), 5/3 (0.35), 8/5 (0.31), φ (0.322)
      aInf = 1.5708
      a0   = -1.5708
      aNeg = 3.1416
      a1   = -0.35
      a2   = 0.72
      a32  = 0.14
      a53  = 0.38
      a85  = 0.25
      aPhi = 0.305
      fareyArcs = concatStr
        ( staticSubCurveSVG (poincareGeodesicD dcx dcy rd aInf a0)   "#1e3a5f" "stroke-width=\"1.2\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a0   a1)   "#1e3a5f" "stroke-width=\"1.2\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a1   aInf) "#1e3a5f" "stroke-width=\"1.2\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd aInf aNeg) "#172554" "stroke-width=\"1.0\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd aNeg a0)   "#172554" "stroke-width=\"1.0\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a1   a2)   "#1e3a5f" "stroke-width=\"1.2\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a2   aInf) "#1e3a5f" "stroke-width=\"1.2\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a1   a32)  "#2563eb" "stroke-width=\"1.1\" stroke-opacity=\"0.75\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a32  a2)   "#2563eb" "stroke-width=\"1.1\" stroke-opacity=\"0.75\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a32  a53)  "#38bdf8" "stroke-width=\"1.1\" stroke-opacity=\"0.8\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a53  a2)   "#38bdf8" "stroke-width=\"1.1\" stroke-opacity=\"0.8\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a32  a85)  "#14b8a6" "stroke-width=\"1.1\" stroke-opacity=\"0.85\""
        ∷ staticSubCurveSVG (poincareGeodesicD dcx dcy rd a85  a53)  "#14b8a6" "stroke-width=\"1.1\" stroke-opacity=\"0.85\""
        ∷ [] )
      -- Spiraling hyperbolic cutting trajectory weaving L·R·L·R… across Farey triangles into cusp φ
      cutSpiralD = pointsToPathD
        ( poincareChordPt dcx dcy rd aNeg aPhi 0.12
        ∷ poincareChordPt dcx dcy rd a0   a1   0.48
        ∷ poincareChordPt dcx dcy rd a1   aInf 0.34
        ∷ poincareChordPt dcx dcy rd a1   a2   0.46
        ∷ poincareChordPt dcx dcy rd a32  a2   0.42
        ∷ poincareChordPt dcx dcy rd a32  a53  0.50
        ∷ poincareChordPt dcx dcy rd a85  a53  0.52
        ∷ poincareChordPt dcx dcy rd a0   aPhi 0.985
        ∷ [] )
      phiCusp = poincareChordPt dcx dcy rd a0 aPhi 1.0
      body = concatStr
        ( lowerPoly ∷ upperPoly
        ∷ kleinGridCols 8
        ∷ svgLine (fst p00) (snd p00) 462.0 (snd p00) "#334155" "stroke-width=\"1.1\""
        ∷ svgLine (fst p00) (snd p00) (fst p00) 36.0  "#334155" "stroke-width=\"1.1\""
        ∷ svgLine (fst p00) (snd p00) (fst pRay) (snd pRay) "#facc15" "stroke-width=\"1.8\" stroke-dasharray=\"6 3\""
        ∷ staticSubCurveSVG lowerSailD "#14b8a6" "stroke-width=\"2.1\""
        ∷ staticSubCurveSVG upperSailD "#38bdf8" "stroke-width=\"2.1\""
        ∷ staticSubCurveSVG altZigD "#facc15" "stroke-width=\"1.2\" stroke-opacity=\"0.65\" stroke-dasharray=\"3 3\""
        ∷ sailDots
        ∷ "<text x=\"68\" y=\"46\" fill=\"#38bdf8\" font-size=\"9.8\" font-family=\"monospace\">Upper Sail (odd p/q &gt; φ) &amp; Lower Sail (even p/q &lt; φ) on ℤ²</text>\n"
        ∷ "<text x=\"414\" y=\"62\" fill=\"#facc15\" font-size=\"10.2\" font-weight=\"700\" font-family=\"monospace\">y = φx</text>\n"
        -- Divider & Bottom Hyperbolic Farey Disk
        ∷ svgLine 38.0 226.0 494.0 226.0 "#1e293b" "stroke-width=\"1\" stroke-dasharray=\"4 4\""
        ∷ svgCircle dcx dcy rd "#334155" "#050914" "stroke-width=\"1.6\""
        ∷ fareyArcs
        ∷ animatedCurveSVG cutSpiralD "#14b8a6" "glow-31" "6.5s"
        ∷ svgCircle (fst phiCusp) (snd phiCusp) 4.2 "#facc15" "#facc15" "class=\"pulse-node\""
        ∷ "<text x=\"" ++s fmtF (dcx -f 4.0) ++s "\" y=\"" ++s fmtF (dcy -f (rd +f 6.0)) ++s "\" fill=\"#94a3b8\" font-size=\"9.5\" font-family=\"monospace\">∞</text>\n"
        ∷ "<text x=\"" ++s fmtF (dcx -f 4.0) ++s "\" y=\"" ++s fmtF (dcy +f (rd +f 13.0)) ++s "\" fill=\"#94a3b8\" font-size=\"9.5\" font-family=\"monospace\">0</text>\n"
        ∷ "<text x=\"" ++s fmtF (fst phiCusp +f 8.0) ++s "\" y=\"" ++s fmtF (snd phiCusp +f 3.0) ++s "\" fill=\"#facc15\" font-size=\"10\" font-weight=\"700\" font-family=\"monospace\">φ=[1;1,1,…]</text>\n"
        ∷ "<text x=\"42\" y=\"442\" fill=\"#14b8a6\" font-size=\"10.2\" font-family=\"monospace\">ℍ² Farey tessellation &amp; Series cutting sequence → φ</text>\n"
        ∷ [] )
  in renderExhibitCard meta31-KleinSails vol8Palette "" body

-- #32: Lamé's Theorem (Fibonacci Euclidean Rings) & L^p Superellipse Morphing Spiral
private
  signedPowF : Float → Float → Float
  signedPowF u e =
    if u <f 0.0
    then negF (primFloatPow (negF u) e)
    else primFloatPow u e

  lamePtF : Float → Float → Float → Pt2
  lamePtF R p θ =
    let e = 2.0 /f p in
    (R *f signedPowF (primFloatCos θ) e , R *f signedPowF (primFloatSin θ) e)

  lameShellD : Float → Float → String
  lameShellD R p =
    pointsToPathD (sampleCurve 220 0.0 τF (lamePtF R p))

svg32-LameSuperellipse : String
svg32-LameSuperellipse =
  let -- 5 Canonical Lamé L^p Superellipse Shells: p ∈ {0.5, 1, 2, 4, 8}
      s05 = lameShellD 64.0  0.5
      s10 = lameShellD 88.0  1.0
      s20 = lameShellD 114.0 2.0
      s40 = lameShellD 140.0 4.0
      s80 = lameShellD 166.0 8.0
      -- Continuous L^{p(θ)} Superellipse Spiral interpolating p : 0.5 → 8.0 across 4 revolutions!
      θMax = 8.0 *f πF
      morphPt : Float → Pt2
      morphPt θ =
        let s = θ /f θMax
            p = 0.5 *f primFloatPow 16.0 s
            R = 38.0 +f (130.0 *f s)
        in lamePtF R p θ
      morphD = pointsToPathD (sampleCurve 480 0.0 θMax morphPt)
      -- Concentric Fibonacci Euclidean step nodes (F_3=2, F_4=3, F_5=5, F_6=8, F_7=13, F_8=21)
      fibNode : Float → Float → String → String
      fibNode rad ang lbl =
        let pt = toScreen (polarPt rad ang) in
        svgCircle (fst pt) (snd pt) 3.5 "#facc15" "#070b15" "stroke-width=\"1.7\""
        ++s "<text x=\"" ++s fmtF (fst pt +f 6.0) ++s "\" y=\"" ++s fmtF (snd pt +f 3.0) ++s "\" fill=\"#fde047\" font-size=\"9.2\" font-family=\"monospace\">" ++s lbl ++s "</text>\n"
      fibMarkers = concatStr
        ( fibNode 38.0  0.40 "(2,1)"
        ∷ fibNode 64.0  1.15 "(3,2)"
        ∷ fibNode 88.0  1.95 "(5,3)"
        ∷ fibNode 114.0 2.75 "(8,5)"
        ∷ fibNode 140.0 3.55 "(13,8)"
        ∷ fibNode 166.0 4.35 "(21,13)"
        ∷ [] )
      body = concatStr
        ( staticSubCurveSVG s05 "#f43f5e" "stroke-width=\"1.3\" stroke-opacity=\"0.68\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG s10 "#facc15" "stroke-width=\"1.3\" stroke-opacity=\"0.68\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG s20 "#38bdf8" "stroke-width=\"1.3\" stroke-opacity=\"0.68\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG s40 "#a78bfa" "stroke-width=\"1.3\" stroke-opacity=\"0.68\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG s80 "#34d399" "stroke-width=\"1.3\" stroke-opacity=\"0.68\" stroke-dasharray=\"4 3\""
        ∷ animatedCurveSVG morphD "#14b8a6" "glow-32" "8.5s"
        ∷ fibMarkers
        ∷ "<text x=\"42\" y=\"50\" fill=\"#facc15\" font-size=\"10.0\" font-family=\"monospace\">Gold nodes: Lamé worst-case Euclid pairs (F_{n+2}, F_{n+1})</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#94a3b8\" font-size=\"10.0\" font-family=\"monospace\">Shells: p = 0.5 (astroid), 1 (diamond), 2, 4, 8 (squircle)</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#14b8a6\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Morphing L^p spiral: |x/a|^p + |y/b|^p = 1 (p: 0.5 → 8)</text>\n"
        ∷ [] )
  in renderExhibitCard meta32-LameSuperellipse vol8Palette polarGrid2D body

-- #33: The p-adic Solenoid (Nested 3D Dyadic Σ_2 Filaments + Radial Bruhat-Tits Tree)
private
  -- Recursive radial dyadic Bruhat-Tits tree (depth d, radius r₀ → r₁, angle θ, spread Δθ)
  bruhatBranch : Nat → Float → Float → Float → Float → String
  bruhatBranch zero    _  _  _ _  = ""
  bruhatBranch (suc d) r₀ dr θ Δθ =
    let r₁  = r₀ +f dr
        p₀  = toScreen (polarPt r₀ θ)
        θL  = θ -f Δθ
        θR  = θ +f Δθ
        pL  = toScreen (polarPt r₁ θL)
        pR  = toScreen (polarPt r₁ θR)
        sub = bruhatBranch d r₁ (dr *f 0.82) θL (Δθ *f 0.5)
              ++s bruhatBranch d r₁ (dr *f 0.82) θR (Δθ *f 0.5)
    in svgLine (fst p₀) (snd p₀) (fst pL) (snd pL) "#17314f" "stroke-width=\"1.15\" stroke-opacity=\"0.72\""
       ++s svgLine (fst p₀) (snd p₀) (fst pR) (snd pR) "#17314f" "stroke-width=\"1.15\" stroke-opacity=\"0.72\""
       ++s svgCircle (fst pL) (snd pL) 1.6 "#1e4976" "#38bdf8" "fill-opacity=\"0.55\""
       ++s svgCircle (fst pR) (snd pR) 1.6 "#1e4976" "#38bdf8" "fill-opacity=\"0.55\""
       ++s sub

  -- 3-stage Smale-Williams / Vietoris-van Dantzig dyadic solenoid embedding in ℝ³
  -- Winds 8 times around the solid torus without closing across nested 2-adic Cantor tubes!
  solenoid3DPt : Float → Float → Pt2
  solenoid3DPt phaseOff t =
    let RMaj = 108.0
        t2   = (0.5   *f t) +f phaseOff
        t4   = (0.25  *f t) +f (0.5 *f phaseOff)
        t8   = (0.125 *f t) +f (0.25 *f phaseOff)
        dr   = (24.0 *f primFloatCos t2) +f (11.0 *f primFloatCos t4) +f (5.0 *f primFloatCos t8)
        dz   = (24.0 *f primFloatSin t2) +f (11.0 *f primFloatSin t4) +f (5.0 *f primFloatSin t8)
        ρ    = RMaj +f dr
    in iso3D (ρ *f primFloatCos t , (ρ *f primFloatSin t , dz))

svg33-PadicSolenoid : String
svg33-PadicSolenoid =
  let -- 3-root radial Bruhat-Tits ultrametric background tree (3 × 2^4 = 48 Cantor leaves)
      btTree = concatStr
        ( svgCircle stageCX stageCY 182.0 "#132338" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ bruhatBranch 4 18.0 46.0 0.0           0.46
        ∷ bruhatBranch 4 18.0 46.0 2.0943951     0.46
        ∷ bruhatBranch 4 18.0 46.0 4.1887902     0.46
        ∷ [] )
      -- Outer bounding 3D solid torus rims (R = 108 ± 42)
      torOuter = pointsToPathD (sampleCurve 100 0.0 τF (λ φ → iso3D (150.0 *f primFloatCos φ , (150.0 *f primFloatSin φ , 0.0))))
      torInner = pointsToPathD (sampleCurve 100 0.0 τF (λ φ → iso3D (66.0  *f primFloatCos φ , (66.0  *f primFloatSin φ , 0.0))))
      -- Primary 8-turn dyadic solenoid thread & shifted 2-adic coset ghost filament
      tSpan    = 15.6 *f πF
      ghostD   = pointsToPathD (sampleCurve 560 0.0 tSpan (solenoid3DPt πF))
      mainSolD = pointsToPathD (sampleCurve 620 0.0 tSpan (solenoid3DPt 0.0))
      -- Highlighted cross-sectional meridian slice at φ = 0 showing Cantor fiber nesting
      sliceD   = pointsToPathD (sampleCurve 64 0.0 τF
                   (λ α → iso3D (108.0 +f (41.0 *f primFloatCos α) , (0.0 , 41.0 *f primFloatSin α))))
      body = concatStr
        ( btTree
        ∷ staticSubCurveSVG torOuter "#1e3a5f" "stroke-width=\"1.1\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG torInner "#1e3a5f" "stroke-width=\"1.1\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG sliceD   "#facc15" "stroke-width=\"1.4\" stroke-dasharray=\"3 2\""
        ∷ staticSubCurveSVG ghostD   "#a78bfa" "stroke-width=\"1.35\" stroke-opacity=\"0.52\""
        ∷ animatedCurveSVG mainSolD  "#14b8a6" "glow-33" "10s"
        ∷ "<text x=\"42\" y=\"50\" fill=\"#38bdf8\" font-size=\"10.0\" font-family=\"monospace\">Radial background: Bruhat–Tits ultrametric tree (ℤ₂)</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#facc15\" font-size=\"10.0\" font-family=\"monospace\">Gold meridian slice: nested Cantor ℤ_p fiber cross-section</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#14b8a6\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Dyadic solenoid Σ₂ = lim_← (ℝ/2ⁿℤ): connected, non-closing</text>\n"
        ∷ [] )
  in renderExhibitCard meta33-PadicSolenoid vol8Palette "" body

-- #34: Sierpiński Arrowhead Curve (Order-6 Single-Stroke L-System) & Pascal's Triangle mod 2
private
  turnHexL : Nat → Nat
  turnHexL 0 = 1
  turnHexL 1 = 2
  turnHexL 2 = 3
  turnHexL 3 = 4
  turnHexL 4 = 5
  turnHexL _ = 0

  turnHexR : Nat → Nat
  turnHexR 0 = 5
  turnHexR 1 = 0
  turnHexR 2 = 1
  turnHexR 3 = 2
  turnHexR 4 = 3
  turnHexR _ = 4

  hexCos : Nat → Float
  hexCos 0 =  1.0
  hexCos 1 =  0.5
  hexCos 2 = -0.5
  hexCos 3 = -1.0
  hexCos 4 = -0.5
  hexCos _ =  0.5

  hexSin : Nat → Float
  hexSin 0 =  0.0
  hexSin 1 =  0.8660254037844386
  hexSin 2 =  0.8660254037844386
  hexSin 3 =  0.0
  hexSin 4 = -0.8660254037844386
  hexSin _ = -0.8660254037844386

  ArrowState : Set
  ArrowState = (Nat × Pt2) × String

  arrowLeaf : Float → Nat → Float → Float → ArrowState
  arrowLeaf step dir x y =
    arrowLeafDone dir (x +f (step *f hexCos dir)) (y +f (step *f hexSin dir))
    where
      arrowLeafScreen : Nat → Pt2 → Pt2 → ArrowState
      arrowLeafScreen d' mathPt scrPt =
        ((d' , mathPt) , (" L " ++s fmtF (fst scrPt) ++s " " ++s fmtF (snd scrPt)))

      arrowLeafDone : Nat → Float → Float → ArrowState
      arrowLeafDone d x₁ y₁ =
        arrowLeafScreen d (x₁ , y₁) (toScreen (x₁ , y₁))

  -- Strict O(3^d) tree evaluator with stack depth O(d) (zero let-duplication in JS backend):
  --   isA = true  : A → B - A - B
  --   isA = false : B → A + B + A
  arrowTree : Nat → Float → Bool → Nat → Float → Float → ArrowState
  arrowTree zero    step _   dir x y = arrowLeaf step dir x y
  arrowTree (suc d) step isA dir x y =
    step1 (arrowTree d step (not isA) dir x y)
    where
      turnFn : Nat → Nat
      turnFn = if isA then turnHexR else turnHexL

      step3 : String → String → ArrowState → ArrowState
      step3 s₁ s₂ r₃ = (fst r₃ , (s₁ ++s s₂ ++s snd r₃))

      step2 : String → ArrowState → ArrowState
      step2 s₁ r₂ =
        step3 s₁ (snd r₂)
          (arrowTree d step (not isA) (turnFn (fst (fst r₂))) (fst (snd (fst r₂))) (snd (snd (fst r₂))))

      step1 : ArrowState → ArrowState
      step1 r₁ =
        step2 (snd r₁)
          (arrowTree d step isA (turnFn (fst (fst r₁))) (fst (snd (fst r₁))) (snd (snd (fst r₁))))

  arrowPathD : Nat → Float → Float → Float → String
  arrowPathD depth step x₀ y₀ =
    let startScr = toScreen (x₀ , y₀) in
    "M " ++s fmtF (fst startScr) ++s " " ++s fmtF (snd startScr) ++s
      snd (arrowTree depth step true 0 x₀ y₀)

  renderPascalDot : Bool → Pt2 → String
  renderPascalDot true  pt =
    svgCircle (fst pt) (snd pt) 2.9 "#facc15" "#facc15" "fill-opacity=\"0.78\" stroke-width=\"0.6\""
  renderPascalDot false pt =
    svgCircle (fst pt) (snd pt) 1.9 "#334155" "none" "stroke-width=\"0.85\" stroke-opacity=\"0.65\""

  pascalCellSvg : Nat → Nat → String
  pascalCellSvg n k =
    renderPascalDot
      (lucasMod2BitSubmask 4 k n)
      (toScreen (((primNatToFloat k -f (0.5 *f primNatToFloat n)) *f 22.4) ,
                 (144.0 -f (primNatToFloat n *f 19.4))))

svg34-SierpinskiArrowhead : String
svg34-SierpinskiArrowhead =
  let pascalOverlay =
        concatStr
          (mapList
            (λ n → concatStr (mapList (pascalCellSvg n) (sampleIndices n)))
            (sampleIndices 15))
      -- Coarse order-2 skeleton (4 × 84.0 = 336px) & fine order-6 single-stroke curve (64 × 5.25 = 336px)
      coarseD = arrowPathD 2 84.0 -168.0 -147.0
      arrow6D = arrowPathD 6 5.25 -168.0 -147.0
      body = concatStr
        ( pascalOverlay
        ∷ staticSubCurveSVG coarseD "#38bdf8" "stroke-width=\"1.3\" stroke-opacity=\"0.42\" stroke-dasharray=\"5 4\""
        ∷ animatedCurveSVG arrow6D "#14b8a6" "glow-34" "11s"
        ∷ "<text x=\"42\" y=\"50\" fill=\"#facc15\" font-size=\"10.0\" font-family=\"monospace\">Gold cells: Pascal C(n,k) ≡ 1 (mod 2) ⇔ carry-free bits</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#38bdf8\" font-size=\"10.0\" font-family=\"monospace\">Void cells: 1 + 1 ≡ 0 (mod 2) carves 3^m gasket hierarchy</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#14b8a6\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Order-6 Arrowhead (729 strokes): d_H = log₂ 3 ≈ 1.585</text>\n"
        ∷ [] )
  in renderExhibitCard meta34-SierpinskiArrowhead vol8Palette "" body

-- #35: Radial Suslin Tree Spiraling Toward ω₁ Horizon & Countable Antichain Slices (ccc)
private
  -- Explicit structurally recursive spiraling Suslin tree on fuel d
  suslinTreeWalk : Nat → Nat → Float → Float → Float → Float → String
  suslinTreeWalk zero    _ _  _  _ _  = ""
  suslinTreeWalk (suc d) h r₀ dr θ Δθ =
    suslinStep d h (r₀ +f dr) (dr *f 0.85) (Δθ *f 0.52)
      (toScreen (polarPt r₀ θ))
      ((θ +f 0.17) -f Δθ) (toScreen (polarPt (r₀ +f dr) ((θ +f 0.17) -f Δθ)))
      ((θ +f 0.17) +f Δθ) (toScreen (polarPt (r₀ +f dr) ((θ +f 0.17) +f Δθ)))
    where
      suslinStep : Nat → Nat → Float → Float → Float → Pt2 → Float → Pt2 → Float → Pt2 → String
      suslinStep d' h' r₁ dr' Δθ' p₀ θL pL θR pR =
        svgLine (fst p₀) (snd p₀) (fst pL) (snd pL) "#1d4ed8" "stroke-width=\"1.2\" stroke-opacity=\"0.68\""
        ++s svgLine (fst p₀) (snd p₀) (fst pR) (snd pR) "#0e7490" "stroke-width=\"1.2\" stroke-opacity=\"0.68\""
        ++s svgCircle (fst pL) (snd pL) 1.65 "#38bdf8" "#38bdf8" "fill-opacity=\"0.62\""
        ++s svgCircle (fst pR) (snd pR) 1.65 "#38bdf8" "#38bdf8" "fill-opacity=\"0.62\""
        ++s suslinTreeWalk d' ((2 * h') + 1) r₁ dr' θL Δθ'
        ++s (if (d' == 1) && mod2Bool h'
             then svgCircle (fst pR) (snd pR) 2.6 "#fb7185" "#070b15" "stroke-width=\"1.4\""
             else suslinTreeWalk d' ((2 * h') + 2) r₁ dr' θR Δθ')

svg35-SuslinTree : String
svg35-SuslinTree =
  let -- Ordinal height rings α = 1, ω, …, ω₁
      ordRings = concatStr
        ( svgCircle stageCX stageCY 44.0  "#1e293b" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ svgCircle stageCX stageCY 78.0  "#1e293b" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
        ∷ svgCircle stageCX stageCY 140.0 "#38bdf8" "none" "stroke-width=\"1.2\" stroke-opacity=\"0.55\" stroke-dasharray=\"5 3\""
        ∷ svgCircle stageCX stageCY 175.0 "#f43f5e" "none" "stroke-width=\"1.8\" stroke-opacity=\"0.85\" stroke-dasharray=\"6 4\""
        ∷ [] )
      -- 4 spiraling radial Suslin trunks branching toward ω₁ without any branch reaching ω₁
      trunks = concatStr
        ( svgCircle stageCX stageCY 4.0 "#14b8a6" "#facc15" "stroke-width=\"1.6\""
        ∷ suslinTreeWalk 5 0 14.0 42.0 0.15  0.34
        ∷ suslinTreeWalk 5 1 14.0 42.0 1.72  0.34
        ∷ suslinTreeWalk 5 2 14.0 42.0 3.29  0.34
        ∷ suslinTreeWalk 5 3 14.0 42.0 4.86  0.34
        ∷ [] )
      -- Primary animated Countable Antichain Slice Ring (ccc: |A| ≤ ℵ₀) at r = 108
      antiPathD = pointsToPathD (sampleCurve 180 0.0 τF (λ φ → polarPt (108.0 +f (3.5 *f primFloatSin (8.0 *f φ))) φ))
      antiDots1 = concatStr
        (mapList
          (λ k →
            let φ  = (primNatToFloat k *f (τF /f 16.0)) +f 0.22
                pt = toScreen (polarPt 108.0 φ)
            in svgCircle (fst pt) (snd pt) 3.4 "#facc15" "#070b15" "stroke-width=\"1.8\" class=\"pulse-node\"")
          (sampleIndices 15))
      antiDots2 = concatStr
        (mapList
          (λ k →
            let φ  = (primNatToFloat k *f (τF /f 12.0)) +f 0.48
                pt = toScreen (polarPt 140.0 φ)
            in svgCircle (fst pt) (snd pt) 2.7 "#38bdf8" "#070b15" "stroke-width=\"1.5\"")
          (sampleIndices 11))
      body = concatStr
        ( ordRings
        ∷ trunks
        ∷ animatedCurveSVG antiPathD "#facc15" "glow-35" "9s"
        ∷ antiDots1
        ∷ antiDots2
        ∷ "<text x=\"42\" y=\"48\" fill=\"#fb7185\" font-size=\"10.0\" font-family=\"monospace\">Crimson outer ring: ω₁ horizon (all branches |C| ≤ ℵ₀)</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#facc15\" font-size=\"10.0\" font-family=\"monospace\">Gold/cyan cut-rings: countable antichains |A| ≤ ℵ₀ (ccc)</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#14b8a6\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">ZFC horizon: Separable ⇒ CCC, converse independent</text>\n"
        ∷ [] )
  in renderExhibitCard meta35-SuslinTree vol8Palette "" body

-- #36: Gödel Numbering, Cantor Pairing Spiral & Lawvere Self-Referential Strange Loop
private
  cantorScreenPt : Nat → Pt2
  cantorScreenPt n =
    let p = cantorUnpair n in
    toScreen ((-156.0 +f (primNatToFloat (fst p) *f 23.0)) ,
              (-124.0 +f (primNatToFloat (snd p) *f 23.0)))

  strangeLoopCenter : Float → Pt2
  strangeLoopCenter t =
    ((146.0 *f primFloatCos t) ,
     ((66.0 *f primFloatSin (2.0 *f t)) +f (24.0 *f primFloatSin t)))

  -- Half-twisted Möbius boundary ribbon closing after 4π (2 revolutions = 360° twist!)
  strangeLoopMobiusRail : Float → Float
  strangeLoopMobiusRail t = 11.5 *f primFloatCos (0.5 *f t)

  strangeLoopRailPt : Float → Pt2
  strangeLoopRailPt t =
    let c  = strangeLoopCenter t
        w  = strangeLoopMobiusRail t
        nx = negF (primFloatSin t) *f w
        ny = primFloatCos t *f w
    in (fst c +f nx , snd c +f ny)

svg36-GodelLawvere : String
svg36-GodelLawvere =
  let -- 1) Bottom-left first-quadrant Cantor Pairing Spiral (n = 0..27 across diagonals x+y = 0..6)
      cIndices   = sampleIndices 27
      cPts       = mapList cantorScreenPt cIndices
      cantorD    = pointsToPathD cPts
      cOrigin    = toScreen (-156.0 , -124.0)
      cXEnd      = toScreen (0.0    , -124.0)
      cYEnd      = toScreen (-156.0 , 32.0)
      cantorAxes = svgLine (fst cOrigin) (snd cOrigin) (fst cXEnd) (snd cXEnd) "#334155" "stroke-width=\"1.2\""
                   ++s svgLine (fst cOrigin) (snd cOrigin) (fst cYEnd) (snd cYEnd) "#334155" "stroke-width=\"1.2\""
      cantorDots = concatStr
        (mapList
          (λ n →
            let pt = cantorScreenPt n in
            svgCircle (fst pt) (snd pt) 2.6 "#38bdf8" "#070b15" "stroke-width=\"1.3\"")
          cIndices)
      -- 2) Upper-right Prime-Exponent Gödel Star Constellation (2^e₁ · 3^e₂ · 5^e₃ …)
      starCenter = toScreen (64.0 , 68.0)
      godelStars = concatStr
        (mapList
          (λ k →
            let ang = (primNatToFloat k *f 0.5235988) +f 0.18
                rad = 34.0 +f (primNatToFloat (mod2NatStar k) *f 24.0)
                pt  = toScreen ((64.0 +f (rad *f primFloatCos ang)) ,
                                (68.0 +f (rad *f primFloatSin ang)))
            in svgLine (fst starCenter) (snd starCenter) (fst pt) (snd pt) "#4c1d95" "stroke-width=\"1.0\" stroke-dasharray=\"3 3\""
               ++s svgCircle (fst pt) (snd pt) 3.1 "#c084fc" "#fde047" "stroke-width=\"1.2\" class=\"pulse-node\"")
          (sampleIndices 11))
      -- 3) Foreground 4π Half-Twisted Möbius Ribbon + Animated Lawvere Strange Loop
      mobiusRailD = pointsToPathD (sampleCurve 360 0.0 (2.0 *f τF) strangeLoopRailPt)
      loopMainD   = pointsToPathD (sampleCurve 260 0.0 τF strangeLoopCenter)
      nexusPt     = toScreen (0.0 , 0.0)
      body = concatStr
        ( cantorAxes
        ∷ staticSubCurveSVG cantorD "#38bdf8" "stroke-width=\"1.55\" stroke-opacity=\"0.78\""
        ∷ cantorDots
        ∷ godelStars
        ∷ svgCircle (fst starCenter) (snd starCenter) 4.2 "#a78bfa" "#facc15" "stroke-width=\"1.5\""
        ∷ staticSubCurveSVG mobiusRailD "#facc15" "stroke-width=\"1.35\" stroke-opacity=\"0.62\" stroke-dasharray=\"5 3\""
        ∷ animatedCurveSVG loopMainD "#14b8a6" "glow-36" "8.5s"
        ∷ svgCircle (fst nexusPt) (snd nexusPt) 5.5 "#facc15" "#070b15" "stroke-width=\"2.0\" class=\"pulse-node\""
        ∷ "<text x=\"54\" y=\"392\" fill=\"#38bdf8\" font-size=\"9.5\" font-family=\"monospace\">ℕ×ℕ ≃ ℕ Cantor spiral</text>\n"
        ∷ "<text x=\"272\" y=\"96\" fill=\"#c084fc\" font-size=\"9.5\" font-family=\"monospace\">Gödel prime-exponent stars ⌜φ⌝</text>\n"
        ∷ "<text x=\"232\" y=\"266\" fill=\"#fde047\" font-size=\"9.6\" font-weight=\"700\" font-family=\"monospace\">b = g(a₀)(a₀) = f(b)</text>\n"
        ∷ "<text x=\"42\" y=\"48\" fill=\"#38bdf8\" font-size=\"10.0\" font-family=\"monospace\">Cantor pairing π(x,y) (cyan) → Gödel syntax code ⌜φ⌝</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#facc15\" font-size=\"10.0\" font-family=\"monospace\">4π Möbius half-twist rail: diagonal self-map f(g(a)(a))</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#14b8a6\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Lawvere Strange Loop: A ↠ (A → B) forces fixed point</text>\n"
        ∷ [] )
  in renderExhibitCard meta36-GodelLawvere vol8Palette "" body
  where
    mod2NatStar : Nat → Nat
    mod2NatStar zero          = 0
    mod2NatStar (suc zero)    = 1
    mod2NatStar (suc (suc zero)) = 2
    mod2NatStar (suc (suc (suc m))) = mod2NatStar m

-- ============================================================================
-- Vol. IX Exhibits (37 - 40): The Langlands Sanctuary
-- ============================================================================

-- #37: Taylor Expansion — 90° Orthogonal Robotic Arm Curling Tangents into Unit Circle & Log Spiral
private
  -- Evaluate ∑_{m=0}^{deg} (i θ)^m / m! scaled by radius R without let-duplication
  evalTaylorLoop : Nat → Nat → Float → Float → Float → Float → Float → Pt2
  evalTaylorLoop zero    _ _ _   _   sx sy = (sx , sy)
  evalTaylorLoop (suc f) k θ chX chY sx sy =
    stepNext (negF chY *f (θ /f primNatToFloat k)) (chX *f (θ /f primNatToFloat k))
    where
      stepNext : Float → Float → Pt2
      stepNext nx ny = evalTaylorLoop f (suc k) θ nx ny (sx +f nx) (sy +f ny)

  taylorPolyPt : Float → Nat → Float → Pt2
  taylorPolyPt R deg θ =
    let p = evalTaylorLoop deg 1 θ 1.0 0.0 1.0 0.0 in
    (R *f fst p , R *f snd p)

  -- Record all N+1 joint coordinates of the 90° orthogonal robotic arm at fixed θ
  taylorArmJoints : Nat → Nat → Float → Float → Float → Float → Float → Float → List Pt2
  taylorArmJoints zero    _ _ _ _   _   sx sy = toScreen (sx , sy) ∷ []
  taylorArmJoints (suc f) k R θ chX chY sx sy =
    toScreen (sx , sy) ∷
      nextJoint (negF chY *f (θ /f primNatToFloat k)) (chX *f (θ /f primNatToFloat k))
    where
      nextJoint : Float → Float → List Pt2
      nextJoint nx ny =
        taylorArmJoints f (suc k) R θ nx ny (sx +f (R *f nx)) (sy +f (R *f ny))

svg37-TaylorSpiral : String
svg37-TaylorSpiral =
  let R        = 88.0
      θArm     = 2.62
      unitCirc = pointsToPathD (sampleCurve 160 0.0 τF (λ φ → polarPt R φ))
      logHalo  = pointsToPathD (sampleCurve 180 0.0 (1.75 *f πF)
                   (λ φ → polarPt (R *f primFloatExp (0.11 *f φ)) φ))
      -- Progressive Taylor polynomial approximations T_1 (tangent), T_2, T_4, T_7 peeling onto S¹
      poly1D   = pointsToPathD (sampleCurve 40  0.0 1.75 (taylorPolyPt R 1))
      poly2D   = pointsToPathD (sampleCurve 80  0.0 2.35 (taylorPolyPt R 2))
      poly4D   = pointsToPathD (sampleCurve 120 0.0 3.05 (taylorPolyPt R 4))
      poly7D   = pointsToPathD (sampleCurve 150 0.0 3.85 (taylorPolyPt R 7))
      -- 10-joint 90° Orthogonal Taylor Robotic Arm from (0,0) → (R,0) → … → R·e^(i·2.62)
      originScr = toScreen (0.0 , 0.0)
      joints    = originScr ∷ taylorArmJoints 10 1 R θArm 1.0 0.0 R 0.0
      armPathD  = pointsToPathD joints
      targetScr = toScreen (polarPt R θArm)
      jointDots = concatStr
        (mapList
          (λ pt → svgCircle (fst pt) (snd pt) 2.8 "#fde047" "#070b15" "stroke-width=\"1.4\"")
          joints)
      body = concatStr
        ( staticSubCurveSVG logHalo  "#a78bfa" "stroke-width=\"1.2\" stroke-opacity=\"0.42\" stroke-dasharray=\"4 4\""
        ∷ staticSubCurveSVG unitCirc "#22d3ee" "stroke-width=\"1.7\" stroke-opacity=\"0.82\" stroke-dasharray=\"5 3\""
        ∷ staticSubCurveSVG poly1D   "#64748b" "stroke-width=\"1.3\" stroke-dasharray=\"3 3\""
        ∷ staticSubCurveSVG poly2D   "#38bdf8" "stroke-width=\"1.35\" stroke-opacity=\"0.62\""
        ∷ staticSubCurveSVG poly4D   "#c084fc" "stroke-width=\"1.4\" stroke-opacity=\"0.68\""
        ∷ staticSubCurveSVG poly7D   "#34d399" "stroke-width=\"1.5\" stroke-opacity=\"0.75\""
        ∷ animatedCurveSVG armPathD  "#f59e0b" "glow-37" "8.5s"
        ∷ jointDots
        ∷ svgCircle (fst targetScr) (snd targetScr) 5.2 "#22d3ee" "none" "stroke-width=\"1.8\" class=\"pulse-node\""
        ∷ "<text x=\"364\" y=\"138\" fill=\"#64748b\" font-size=\"9.3\" font-family=\"monospace\">n=1 tangent</text>\n"
        ∷ "<text x=\"108\" y=\"118\" fill=\"#34d399\" font-size=\"9.3\" font-family=\"monospace\">n=7 Taylor osculation</text>\n"
        ∷ "<text x=\"42\" y=\"48\" fill=\"#22d3ee\" font-size=\"10.0\" font-family=\"monospace\">Cyan circle e^(iθ) &amp; violet log-spiral e^((σ+i)θ)</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#fde047\" font-size=\"10.0\" font-family=\"monospace\">Gold 90° robotic arm: c_{n+1} = i·(θ/(n+1))·c_n</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#f59e0b\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Microscopic Taylor engine &amp; local vanishing order r</text>\n"
        ∷ [] )
  in renderExhibitCard meta37-TaylorSpiral vol9Palette polarGrid2D body

-- #38: Dirichlet Series — Head-to-Tail Vector Symphony of χ₄(n) and Möbius μ(n)
private
  chi4SignF : Nat → Float
  chi4SignF zero                      =  0.0
  chi4SignF (suc zero)                =  1.0
  chi4SignF (suc (suc zero))          =  0.0
  chi4SignF (suc (suc (suc zero)))    = -1.0
  chi4SignF (suc (suc (suc (suc n)))) = chi4SignF n

  inNatList : Nat → List Nat → Bool
  inNatList _ []       = false
  inNatList n (x ∷ xs) = if n == x then true else inNatList n xs

  -- Exact Möbius function μ(n) for n = 1..30 via O(1) Nat list membership
  moebiusSmallF : Nat → Float
  moebiusSmallF n =
    if inNatList n (1 ∷ 6 ∷ 10 ∷ 14 ∷ 15 ∷ 21 ∷ 22 ∷ 26 ∷ [])
    then 1.0
    else if inNatList n (2 ∷ 3 ∷ 5 ∷ 7 ∷ 11 ∷ 13 ∷ 17 ∷ 19 ∷ 23 ∷ 29 ∷ 30 ∷ [])
         then -1.0
         else 0.0

  -- Head-to-tail partial-sum polygon for ∑_{n=1}^N a(n) · n^(-σ) · e^(-i t ln n)
  -- Uses `with` pattern-matching (lazy branch dispatch in Agda JS) instead of strict `if_then_else_`!
  dirichletPolygon : Nat → Nat → (Nat → Float) → Float → Float → Float → Float → Float → List Pt2
  dirichletPolygon zero    _ _     _  _ _ _  _  = []
  dirichletPolygon (suc f) n coeff sc σ t ax ay with (coeff n <f 0.05) && (negF 0.05 <f coeff n)
  ... | true  = dirichletPolygon f (suc n) coeff sc σ t ax ay
  ... | false =
    advanceVec
      (ax +f (((sc *f coeff n) /f primFloatPow (primNatToFloat n) σ) *f
                primFloatCos (negF (t *f primFloatLog (primNatToFloat n)))))
      (ay +f (((sc *f coeff n) /f primFloatPow (primNatToFloat n) σ) *f
                primFloatSin (negF (t *f primFloatLog (primNatToFloat n)))))
    where
      advanceVec : Float → Float → List Pt2
      advanceVec nx ny =
        toScreen (nx , ny) ∷ dirichletPolygon f (suc n) coeff sc σ t nx ny

  -- Continuous parameter sweep of L(1/2 + i t, χ₄) via 24 odd terms
  evalChi4Sweep : Nat → Nat → Float → Float → Float → Pt2
  evalChi4Sweep zero    _ _ sx sy = (sx , sy)
  evalChi4Sweep (suc f) k t sx sy =
    let n   = (2 * k) + 1
        nF  = primNatToFloat n
        sgn = chi4SignF n
        amp = (108.0 *f sgn) /f primFloatSqrt nF
        ang = negF (t *f primFloatLog nF)
    in evalChi4Sweep f (suc k) t
         (sx +f (amp *f primFloatCos ang))
         (sy +f (amp *f primFloatSin ang))

svg38-DirichletEngine : String
svg38-DirichletEngine =
  let startChi4 = toScreen (-96.0 , -18.0)
      chi4Pts   = startChi4 ∷ dirichletPolygon 55 1 chi4SignF 142.0 0.48 15.4 -96.0 -18.0
      chi4PathD = pointsToPathD chi4Pts
      startMu   = toScreen (-48.0 , 54.0)
      muPts     = startMu ∷ dirichletPolygon 30 1 moebiusSmallF 118.0 0.52 12.6 -48.0 54.0
      muPathD   = pointsToPathD muPts
      sweepD    = pointsToPathD (sampleCurve 240 0.4 17.5 (λ t → evalChi4Sweep 18 0 t -96.0 -18.0))
      chi4Nodes = concatStr
        (mapList (λ p → svgCircle (fst p) (snd p) 2.2 "#fde047" "#070b15" "stroke-width=\"1.1\"") chi4Pts)
      muNodes   = concatStr
        (mapList (λ p → svgCircle (fst p) (snd p) 2.0 "#22d3ee" "#070b15" "stroke-width=\"1.0\"") muPts)
      body = concatStr
        ( staticSubCurveSVG sweepD  "#a78bfa" "stroke-width=\"1.35\" stroke-opacity=\"0.50\" stroke-dasharray=\"4 3\""
        ∷ staticSubCurveSVG muPathD "#22d3ee" "stroke-width=\"1.65\" stroke-opacity=\"0.82\""
        ∷ muNodes
        ∷ animatedCurveSVG chi4PathD "#f59e0b" "glow-38" "9.5s"
        ∷ chi4Nodes
        ∷ "<text x=\"42\" y=\"48\" fill=\"#fde047\" font-size=\"10.0\" font-family=\"monospace\">Gold vectors: Dirichlet L(s, χ₄) = ∑ χ₄(n) n^(-σ-it)</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#22d3ee\" font-size=\"10.0\" font-family=\"monospace\">Cyan vectors: Möbius ∑ μ(n) n^(-s)  (μ * ζ = 1)</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#f59e0b\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Logarithmic rotor symphony: phase_n(t) = -t · ln n</text>\n"
        ∷ [] )
  in renderExhibitCard meta38-DirichletEngine vol9Palette polarGrid2D body

-- #39: Birch & Swinnerton-Dyer — Elliptic Curve y² = x³ - x & L(E, 1 + it) at Storm's Eye
private
  -- Exact non-zero Hasse-Weil coefficients (n, a_n) of congruent-number curve E : y² = x³ - x (N = 32)
  bsdCoeffTerms : List (Float × Float)
  bsdCoeffTerms =
      (1.0  ,   1.0)
    ∷ (5.0  ,  -2.0)
    ∷ (9.0  ,  -3.0)
    ∷ (13.0 ,   6.0)
    ∷ (17.0 ,   2.0)
    ∷ (25.0 ,  -1.0)
    ∷ (29.0 , -10.0)
    ∷ (37.0 ,  -2.0)
    ∷ (41.0 ,  10.0)
    ∷ (45.0 ,   6.0)
    ∷ (49.0 ,  -7.0)
    ∷ (53.0 , -14.0)
    ∷ (61.0 , -10.0)
    ∷ (65.0 , -12.0)
    ∷ []

  evalBSDSpiralAcc : Float → Float → Float → List (Float × Float) → Pt2
  evalBSDSpiralAcc _ sx sy [] = (sx , sy)
  evalBSDSpiralAcc t sx sy ((nF , an) ∷ rest) =
    let damp = primFloatExp (negF (nF /f 36.0))
        amp  = (138.0 *f (an /f nF)) *f damp
        ang  = negF (t *f primFloatLog nF)
    in evalBSDSpiralAcc t
         (sx +f (amp *f primFloatCos ang))
         (sy +f (amp *f primFloatSin ang))
         rest

  bsdSpiralPt : Float → Pt2
  bsdSpiralPt t = evalBSDSpiralAcc t -32.0 0.0 bsdCoeffTerms

  -- Real locus of E : y² = x³ - x (oval x ∈ [-1, 0] + unbounded branch x ∈ [1, 2.2])
  ellipticOvalPt : Float → Pt2
  ellipticOvalPt α =
    let x   = -0.5 +f (0.5 *f primFloatCos α)
        rhs = (x *f (x *f x)) -f x
        mag = if rhs <f 0.0 then 0.0 else primFloatSqrt rhs
        y   = if primFloatSin α <f 0.0 then negF mag else mag
    in (-128.0 +f (46.0 *f x) , 96.0 +f (46.0 *f y))

  ellipticBranchPt : Bool → Float → Pt2
  ellipticBranchPt isTop u =
    let x   = 1.0 +f u
        rhs = (x *f (x *f x)) -f x
        mag = if rhs <f 0.0 then 0.0 else primFloatSqrt rhs
        y   = if isTop then mag else negF mag
    in (-128.0 +f (46.0 *f x) , 96.0 +f (46.0 *f y))

  -- Exact 7 affine points of y² ≡ x³ - x (mod 13) (#E(𝔽_13) = 8, a_13 = +6)
  f13Points : List (Float × Float)
  f13Points =
    (0.0 , 0.0) ∷ (1.0 , 0.0) ∷ (5.0 , 4.0) ∷ (5.0 , 9.0) ∷
    (7.0 , 5.0) ∷ (7.0 , 8.0) ∷ (12.0 , 0.0) ∷ []

svg39-BSDElliptic : String
svg39-BSDElliptic =
  let ovalD    = pointsToPathD (sampleCurve 100 0.0 τF ellipticOvalPt)
      branchUp = pointsToPathD (sampleCurve 60 0.0 1.25 (ellipticBranchPt true))
      branchDn = pointsToPathD (sampleCurve 60 0.0 1.25 (ellipticBranchPt false))
      bsdD     = pointsToPathD (sampleCurve 360 -15.5 15.5 bsdSpiralPt)
      eyeScr   = toScreen (-32.0 , 0.0)
      valAt1   = toScreen (bsdSpiralPt 0.0)
      f13Dots  = concatStr
        (mapList
          (λ pq →
            let pt = toScreen ((78.0 +f (fst pq *f 6.6)) , (72.0 +f (snd pq *f 6.6))) in
            svgCircle (fst pt) (snd pt) 2.5 "#c084fc" "#fde047" "stroke-width=\"1.0\"")
          f13Points)
      body = concatStr
        ( -- Background inset 1: Real curve E(ℝ) : y² = x³ - x
          staticSubCurveSVG ovalD    "#38bdf8" "stroke-width=\"1.55\" stroke-opacity=\"0.65\""
        ∷ staticSubCurveSVG branchUp "#38bdf8" "stroke-width=\"1.55\" stroke-opacity=\"0.65\""
        ∷ staticSubCurveSVG branchDn "#38bdf8" "stroke-width=\"1.55\" stroke-opacity=\"0.65\""
        ∷ "<text x=\"46\" y=\"76\" fill=\"#38bdf8\" font-size=\"9.2\" font-family=\"monospace\">E(ℝ): y² = x³ - x</text>\n"
        -- Background inset 2: Finite-field 𝔽₁₃ fingerprint (a₁₃ = +6)
        ∷ "<rect x=\"336\" y=\"76\" width=\"98\" height=\"98\" rx=\"6\" fill=\"#091022\" stroke=\"#334155\" stroke-width=\"1\"/>\n"
        ∷ f13Dots
        ∷ "<text x=\"341\" y=\"187\" fill=\"#c084fc\" font-size=\"9.0\" font-family=\"monospace\">#E(𝔽₁₃)=8, a₁₃=6</text>\n"
        -- Storm's Eye s = 1 Taylor vanishing-order gauge rings (r = 1, 2, …)
        ∷ svgCircle (fst eyeScr) (snd eyeScr) 14.0 "#fde047" "none" "stroke-width=\"1.2\" stroke-dasharray=\"3 2\" class=\"pulse-node\""
        ∷ svgCircle (fst eyeScr) (snd eyeScr) 30.0 "#f59e0b" "none" "stroke-width=\"1.0\" stroke-opacity=\"0.62\" stroke-dasharray=\"4 3\""
        ∷ svgCircle (fst eyeScr) (snd eyeScr) 48.0 "#f59e0b" "none" "stroke-width=\"0.9\" stroke-opacity=\"0.38\" stroke-dasharray=\"4 4\""
        -- Main Hasse-Weil L(E, 1 + it) trajectory
        ∷ animatedCurveSVG bsdD "#f59e0b" "glow-39" "10s"
        ∷ svgCircle (fst eyeScr) (snd eyeScr) 3.8 "#f43f5e" "#070b15" "stroke-width=\"1.8\""
        ∷ svgCircle (fst valAt1) (snd valAt1) 4.6 "#22d3ee" "#fde047" "stroke-width=\"1.8\" class=\"pulse-node\""
        ∷ "<text x=\"" ++s fmtF (fst eyeScr -f 34.0) ++s "\" y=\"" ++s fmtF (snd eyeScr +f 27.0) ++s "\" fill=\"#fb7185\" font-size=\"9.2\" font-family=\"monospace\">0 ∈ ℂ (r≥1)</text>\n"
        ∷ "<text x=\"" ++s fmtF (fst valAt1 +f 8.0) ++s "\" y=\"" ++s fmtF (snd valAt1 +f 4.0) ++s "\" fill=\"#22d3ee\" font-size=\"9.3\" font-weight=\"700\" font-family=\"monospace\">L(E,1)≠0 (r=0)</text>\n"
        ∷ "<text x=\"42\" y=\"48\" fill=\"#fde047\" font-size=\"10.0\" font-family=\"monospace\">Hasse–Weil spiral L(E, 1 + it) from Frobenius traces a_p</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#22d3ee\" font-size=\"10.0\" font-family=\"monospace\">Gold eye rings: Taylor order L(E,s) = c_r(s - 1)^r + ⋯</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#f59e0b\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">BSD Conjecture (Prop): ord_{s=1} L(E, s) = rank E(ℚ)</text>\n"
        ∷ [] )
  in renderExhibitCard meta39-BSDElliptic vol9Palette "" body

-- #40: Langlands L-Functions & Modularity — Twin Galois & Automorphic Spirals Phase-Locking into One
private
  -- Shared unified core L-spiral trajectory as u : 0 → 1 winds 4.5 revolutions inward
  unifiedCorePt : Float → Pt2
  unifiedCorePt u =
    let θ = 9.0 *f (πF *f u)
        r = (146.0 *f (1.0 -f (0.82 *f u))) +f (8.0 *f primFloatSin (3.0 *f θ))
    in polarPt r θ

  -- Decay envelope (1 - u)³ → 0 pulling Galois & Automorphic universes into exact phase-lock!
  sepDecay : Float → Float
  sepDecay u =
    let d = if 0.68 <f u then 0.0 else ((0.68 -f u) /f 0.68) in
    d *f (d *f d)

  galoisSpiralPt : Float → Pt2
  galoisSpiralPt u =
    let c   = unifiedCorePt u
        env = sepDecay u
        φ   = 5.0 *f (πF *f u)
    in ((fst c -f (108.0 *f env)) +f (18.0 *f env *f primFloatCos φ) ,
        (snd c +f (66.0  *f env)) +f (18.0 *f env *f primFloatSin φ))

  automorphicSpiralPt : Float → Pt2
  automorphicSpiralPt u =
    let c   = unifiedCorePt u
        env = sepDecay u
        φ   = 5.0 *f (πF *f u)
    in ((fst c +f (108.0 *f env)) -f (18.0 *f env *f primFloatCos φ) ,
        (snd c -f (66.0  *f env)) -f (18.0 *f env *f primFloatSin φ))

svg40-LanglandsUnification : String
svg40-LanglandsUnification =
  let galoisD      = pointsToPathD (sampleCurve 360 0.0 1.0 galoisSpiralPt)
      automorphicD = pointsToPathD (sampleCurve 360 0.0 1.0 automorphicSpiralPt)
      unifiedTailD = pointsToPathD (sampleCurve 160 0.68 1.0 unifiedCorePt)
      -- Subtle SL(2, ℤ) modular fundamental domain arc in upper-right background
      modArcD      = pointsToPathD (sampleCurve 40 1.0472 2.0944
                       (λ α → (118.0 +f (62.0 *f primFloatCos α) , 64.0 +f (62.0 *f primFloatSin α))))
      modWallL     = toScreen (87.0  , 117.7)
      modWallLTop  = toScreen (87.0  , 168.0)
      modWallR     = toScreen (149.0 , 117.7)
      modWallRTop  = toScreen (149.0 , 168.0)
      -- Resonance rungs linking Galois a_p and Automorphic c_p before phase-lock
      rungs = concatStr
        (mapList
          (λ k →
            let u  = primNatToFloat k *f 0.062
                pG = toScreen (galoisSpiralPt u)
                pA = toScreen (automorphicSpiralPt u)
            in svgLine (fst pG) (snd pG) (fst pA) (snd pA) "#334155" "stroke-width=\"0.9\" stroke-opacity=\"0.55\" stroke-dasharray=\"3 3\"")
          (sampleIndices 10))
      endCore = toScreen (unifiedCorePt 1.0)
      body = concatStr
        ( -- Modular SL(2, ℤ) fundamental domain emblem
          staticSubCurveSVG modArcD "#1e3a5f" "stroke-width=\"1.4\" stroke-dasharray=\"4 3\""
        ∷ svgLine (fst modWallL) (snd modWallL) (fst modWallLTop) (snd modWallLTop) "#1e3a5f" "stroke-width=\"1.3\" stroke-dasharray=\"4 3\""
        ∷ svgLine (fst modWallR) (snd modWallR) (fst modWallRTop) (snd modWallRTop) "#1e3a5f" "stroke-width=\"1.3\" stroke-dasharray=\"4 3\""
        ∷ "<text x=\"354\" y=\"72\" fill=\"#38bdf8\" font-size=\"9.0\" font-family=\"monospace\">ℍ / SL(2,ℤ)</text>\n"
        ∷ rungs
        -- Dual synchronized 9s animated trajectories: gold Galois & cyan Automorphic fuse into one!
        ∷ animatedCurveSVG automorphicD "#22d3ee" "glow-40" "9s"
        ∷ animatedCurveSVG galoisD      "#f59e0b" "glow-40" "9s"
        ∷ staticSubCurveSVG unifiedTailD "#fde047" "stroke-width=\"3.1\" stroke-opacity=\"0.92\""
        ∷ svgCircle (fst endCore) (snd endCore) 5.5 "#ffffff" "#fde047" "stroke-width=\"2.0\" class=\"pulse-node\""
        ∷ "<text x=\"46\" y=\"92\" fill=\"#f59e0b\" font-size=\"9.5\" font-weight=\"700\" font-family=\"monospace\">Galois ρ_E (a_p)</text>\n"
        ∷ "<text x=\"346\" y=\"392\" fill=\"#22d3ee\" font-size=\"9.5\" font-weight=\"700\" font-family=\"monospace\">Automorphic π_f (c_p)</text>\n"
        ∷ "<text x=\"214\" y=\"256\" fill=\"#fde047\" font-size=\"9.8\" font-weight=\"700\" font-family=\"monospace\">L(ρ, s) ≡ L(π, s)</text>\n"
        ∷ "<text x=\"42\" y=\"48\" fill=\"#fde047\" font-size=\"10.0\" font-family=\"monospace\">Gold Galois spiral (a_p) + Cyan Modular spiral (Hecke c_p)</text>\n"
        ∷ "<text x=\"42\" y=\"424\" fill=\"#22d3ee\" font-size=\"10.0\" font-family=\"monospace\">Phase-locking reciprocity: local Satake factors coincide</text>\n"
        ∷ "<text x=\"42\" y=\"440\" fill=\"#f59e0b\" font-size=\"10.3\" font-weight=\"700\" font-family=\"monospace\">Langlands Sanctuary: Erlangen Symmetry → Grand Unification</text>\n"
        ∷ [] )
  in renderExhibitCard meta40-LanglandsUnification vol9Palette polarGrid2D body

-- ============================================================================
-- Masterpiece #00: Grand Unification & Dualities Architectural Map (960 x 560)
-- ============================================================================

private
  miniGlyphPath : Float → Float → Float → String
  miniGlyphPath cx cy scale =
    pointsToPathD
      (mapList
        (λ k →
          let θ = primNatToFloat k *f 0.22
              r = scale *f primFloatExp (0.11 *f θ)
          in (cx +f (r *f primFloatCos θ) , cy -f (r *f primFloatSin θ)))
        (sampleIndices 48))

  realmBox : Float → Float → String → String → String → String → String
  realmBox x y color vol title sub =
    concatStr
      ( "<rect x=\"" ++s fmtF x ++s "\" y=\"" ++s fmtF y ++s "\" width=\"264\" height=\"96\" rx=\"12\" fill=\"#0b1222\" stroke=\"" ++s color ++s "\" stroke-opacity=\"0.65\" stroke-width=\"1.4\"/>\n"
      ∷ "<text x=\"" ++s fmtF (x +f 14.0) ++s "\" y=\"" ++s fmtF (y +f 22.0) ++s "\" fill=\"" ++s color ++s "\" font-size=\"10.4\" font-weight=\"700\" font-family=\"'Segoe UI', sans-serif\">" ++s xmlEscape vol ++s "</text>\n"
      ∷ "<text x=\"" ++s fmtF (x +f 14.0) ++s "\" y=\"" ++s fmtF (y +f 43.0) ++s "\" fill=\"#f8fafc\" font-size=\"12.6\" font-weight=\"700\" font-family=\"'Segoe UI', sans-serif\">" ++s xmlEscape title ++s "</text>\n"
      ∷ "<text x=\"" ++s fmtF (x +f 14.0) ++s "\" y=\"" ++s fmtF (y +f 64.0) ++s "\" fill=\"#94a3b8\" font-size=\"10.0\" font-family=\"'Consolas', monospace\">" ++s xmlEscape sub ++s "</text>\n"
      ∷ "<path d=\"" ++s miniGlyphPath (x +f 234.0) (y +f 66.0) 1.35 ++s "\" fill=\"none\" stroke=\"" ++s color ++s "\" stroke-width=\"1.5\" stroke-opacity=\"0.85\"/>\n"
      ∷ [] )

svg00-UnificationMap : String
svg00-UnificationMap =
  concatStr
    ( "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 1020 580\" width=\"1020\" height=\"580\">\n"
    ∷ "<defs>\n"
    ∷ "  <radialGradient id=\"u-bg\" cx=\"50%\" cy=\"48%\" r=\"65%\"><stop offset=\"0%\" stop-color=\"#111c38\"/><stop offset=\"100%\" stop-color=\"#050811\"/></radialGradient>\n"
    ∷ "  <style>\n"
    ∷ "    .bridge-flow { stroke-dasharray: 8 6; animation: march 18s linear infinite; }\n"
    ∷ "    @keyframes march { to { stroke-dashoffset: -280; } }\n"
    ∷ "  </style>\n"
    ∷ "</defs>\n"
    ∷ "<rect width=\"1020\" height=\"580\" rx=\"18\" fill=\"url(#u-bg)\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n"
    -- Header (Count-free so future spiral expansions stay evergreen)
    ∷ "<text x=\"510\" y=\"35\" text-anchor=\"middle\" fill=\"#f8fafc\" font-size=\"18.5\" font-weight=\"700\" font-family=\"'Segoe UI', system-ui, sans-serif\">GRAND UNIFICATION OF MATHEMATICAL SPIRALS (VOL. I – IX)</text>\n"
    ∷ "<text x=\"510\" y=\"56\" text-anchor=\"middle\" fill=\"#94a3b8\" font-size=\"10.8\" font-family=\"'Consolas', monospace\">Erlangen Program (Klein 1872) × Noether Symmetry × Thurston Nil × p-adic &amp; Gödel × Langlands Sanctuary</text>\n"
    -- Animated Bridge Arcs (Symmetric 4-Left + Central Vol. VI + 4-Right Architecture)
    ∷ "<path class=\"bridge-flow\" d=\"M 290 132 C 330 132, 342 214, 314 236\" fill=\"none\" stroke=\"#fbbf24\" stroke-width=\"2\"/>\n"
    ∷ "<path class=\"bridge-flow\" d=\"M 730 132 C 690 132, 678 214, 706 236\" fill=\"none\" stroke=\"#22d3ee\" stroke-width=\"2\"/>\n"
    ∷ "<path class=\"bridge-flow\" d=\"M 290 108 C 415 108, 605 108, 730 108\" fill=\"none\" stroke=\"#38bdf8\" stroke-width=\"2.2\"/>\n"
    ∷ "<path class=\"bridge-flow\" d=\"M 290 246 L 314 246\" fill=\"none\" stroke=\"#c084fc\" stroke-width=\"2\"/>\n"
    ∷ "<path class=\"bridge-flow\" d=\"M 730 246 L 706 246\" fill=\"none\" stroke=\"#f43f5e\" stroke-width=\"2\"/>\n"
    ∷ "<path class=\"bridge-flow\" d=\"M 290 360 C 334 360, 352 346, 372 340\" fill=\"none\" stroke=\"#34d399\" stroke-width=\"2\"/>\n"
    ∷ "<path class=\"bridge-flow\" d=\"M 730 360 C 686 360, 668 346, 648 340\" fill=\"none\" stroke=\"#fb923c\" stroke-width=\"2.0\"/>\n"
    ∷ "<path class=\"bridge-flow\" d=\"M 290 474 C 350 474, 395 474, 420 474\" fill=\"none\" stroke=\"#14b8a6\" stroke-width=\"2.2\"/>\n"
    ∷ "<path class=\"bridge-flow\" d=\"M 730 474 C 670 474, 625 474, 600 474\" fill=\"none\" stroke=\"#f59e0b\" stroke-width=\"2.2\"/>\n"
    -- Left Realm Cards (4 Volumes): Vol I, III, IV, VIII
    ∷ realmBox 26.0  84.0  "#fbbf24" "VOL. I · PLANAR & COMPLEX (#01–11)" "2D Sim(2), Cesàro & Möbius" "Inversion r↔1/r · κ(s)=as^m"
    ∷ realmBox 26.0  198.0 "#c084fc" "VOL. III · HIGHER-DIM (#19–20)" "SO(2k) Orbits & S³ Hopf" "Clifford Torus · S¹→S³→S²"
    ∷ realmBox 26.0  312.0 "#34d399" "VOL. IV · INFINITE-DIM (#21–23)" "Hilbert U(ℋ) Screw Lines" "Schoenberg · Wiener · Stone"
    ∷ realmBox 26.0  426.0 "#14b8a6" "VOL. VIII · ARITH. & METAMATH (#31–36)" "GL(2,ℤ), Σ_p, Suslin & Gödel" "Klein · L^p · ccc · Lawvere"
    -- Right Realm Cards (4 Volumes): Vol II, V, VII, IX
    ∷ realmBox 730.0 84.0  "#22d3ee" "VOL. II · 3D SPACE (#12–18)" "SE(3) Screws, S² & T² Knots" "Frenet κ,τ · Lancret · DNA"
    ∷ realmBox 730.0 198.0 "#f43f5e" "VOL. V · LORENTZIAN (#24)" "Gödel Rotating Universe" "r > r_c ⇒ g_φφ < 0 (CTCs)"
    ∷ realmBox 730.0 312.0 "#fb923c" "VOL. VII · BEYOND ERLANGEN (#25–30)" "ζ, Curlicue, Sacks & Physics" "Limit Cycle · Kerr · Beltrami"
    ∷ realmBox 730.0 426.0 "#f59e0b" "VOL. IX · LANGLANDS (#37–40)" "Taylor, L-Series, BSD & Wiles" "e^(iθ) · χ₄ · E(ℚ) · L(ρ)=L(π)"
    -- Top Conformal Bridge Pill (Theorems I - III)
    ∷ "<rect x=\"318\" y=\"84\" width=\"384\" height=\"46\" rx=\"10\" fill=\"#091326\" stroke=\"#38bdf8\" stroke-opacity=\"0.6\" stroke-width=\"1.2\"/>\n"
    ∷ "<text x=\"510\" y=\"103\" text-anchor=\"middle\" fill=\"#38bdf8\" font-size=\"10.8\" font-weight=\"700\" font-family=\"'Segoe UI', sans-serif\">Theorems I–III · Inversion, Halley &amp; Cesàro</text>\n"
    ∷ "<text x=\"510\" y=\"120\" text-anchor=\"middle\" fill=\"#bae6fd\" font-size=\"10.0\" font-family=\"'Consolas', monospace\">r ↔ 1/r · S² Loxodrome → Log Spiral · κ = as^m</text>\n"
    -- Central Vol. VI Unifying Spine (Theorems IV - VI)
    ∷ "<rect x=\"314\" y=\"166\" width=\"392\" height=\"186\" rx=\"16\" fill=\"#131c36\" stroke=\"#fbbf24\" stroke-width=\"2\"/>\n"
    ∷ "<text x=\"510\" y=\"191\" text-anchor=\"middle\" fill=\"#fbbf24\" font-size=\"11\" font-weight=\"700\" letter-spacing=\"0.8\" font-family=\"sans-serif\">VOL. VI · GRAND UNIFICATION (SETS IV – VI)</text>\n"
    ∷ "<text x=\"510\" y=\"216\" text-anchor=\"middle\" fill=\"#ffffff\" font-size=\"13.6\" font-weight=\"700\" font-family=\"'Consolas', monospace\">γ(t) = exp(tA)v₀ ,  K_h = J_z + h P_z</text>\n"
    ∷ "<text x=\"510\" y=\"242\" text-anchor=\"middle\" fill=\"#cbd5e1\" font-size=\"10.5\" font-family=\"sans-serif\">Set IV · Erlangen–Lie Orbits &amp; Universal Cover ℝ → S¹</text>\n"
    ∷ "<text x=\"510\" y=\"266\" text-anchor=\"middle\" fill=\"#fde68a\" font-size=\"10.5\" font-family=\"sans-serif\">Set V · Emmy Noether Helical Conservation d(J_z+hP_z)/dt=0</text>\n"
    ∷ "<text x=\"510\" y=\"290\" text-anchor=\"middle\" fill=\"#c4b5fd\" font-size=\"10.5\" font-family=\"sans-serif\">Set VI · Thurston Nil [X,Y]=Z vs Simply Connected S³</text>\n"
    ∷ "<line x1=\"338\" y1=\"308\" x2=\"682\" y2=\"308\" stroke=\"#263459\" stroke-width=\"1\"/>\n"
    ∷ "<text x=\"510\" y=\"329\" text-anchor=\"middle\" fill=\"#34d399\" font-size=\"10.1\" font-family=\"'Consolas', monospace\">100% Zero-Sorry · Agda --safe · Arend HoTT · Lean 4.8</text>\n"
    -- Bottom Frontier Sanctuary Banner (Vol. VII, Vol. VIII & Vol. IX)
    ∷ "<rect x=\"314\" y=\"382\" width=\"392\" height=\"140\" rx=\"12\" fill=\"#0d1924\" stroke=\"#f59e0b\" stroke-opacity=\"0.78\" stroke-width=\"1.5\"/>\n"
    ∷ "<text x=\"510\" y=\"405\" text-anchor=\"middle\" fill=\"#fde047\" font-size=\"10.8\" font-weight=\"700\" font-family=\"'Segoe UI', sans-serif\">Erlangen → Metamathematics → Langlands Sanctuary</text>\n"
    ∷ "<text x=\"510\" y=\"428\" text-anchor=\"middle\" fill=\"#fed7aa\" font-size=\"9.8\" font-family=\"'Consolas', monospace\">Vol. VII: Riemann ζ · Curlicue · Sacks · Kerr · Beltrami</text>\n"
    ∷ "<text x=\"510\" y=\"450\" text-anchor=\"middle\" fill=\"#99f6e4\" font-size=\"9.8\" font-family=\"'Consolas', monospace\">Vol. VIII: Klein · Lamé · Σ_p · Sierpiński · Suslin · Gödel</text>\n"
    ∷ "<text x=\"510\" y=\"472\" text-anchor=\"middle\" fill=\"#fde68a\" font-size=\"9.8\" font-family=\"'Consolas', monospace\">Vol. IX: Taylor e^(iθ) · Dirichlet L · BSD · L(ρ,s)=L(π,s)</text>\n"
    ∷ "<text x=\"510\" y=\"498\" text-anchor=\"middle\" fill=\"#94a3b8\" font-size=\"9.7\" font-family=\"'Consolas', monospace\">Klein Erlangen (1872) ⟷ Langlands Reciprocity (1967)</text>\n"
    ∷ "</svg>\n"
    ∷ [] )

-- ============================================================================
-- Exported Master Asset Bundle: (filename × svgMarkup) — 43 Animated SVGs
-- ============================================================================

allSvgFiles : List (String × String)
allSvgFiles =
    ("00-leibniz-overture.svg"            , svg00-LeibnizOverture)
  ∷ ("00-unification-map.svg"             , svg00-UnificationMap)
  ∷ ("01-archimedean.svg"                 , svg01-Archimedean)
  ∷ ("02-fermat.svg"                      , svg02-Fermat)
  ∷ ("03-hyperbolic.svg"                  , svg03-Hyperbolic)
  ∷ ("04-lituus.svg"                      , svg04-Lituus)
  ∷ ("05-logarithmic.svg"                 , svg05-Logarithmic)
  ∷ ("06-golden-fibonacci.svg"            , svg06-Golden)
  ∷ ("07-euler-clothoid.svg"              , svg07-Clothoid)
  ∷ ("08-cotes.svg"                       , svg08-Cotes)
  ∷ ("09-theodorus.svg"                   , svg09-Theodorus)
  ∷ ("10-ulam-prime.svg"                  , svg10-Ulam)
  ∷ ("11-mobius-smith.svg"                , svg11-Smith)
  ∷ ("12-circular-helix.svg"              , svg12-Helix)
  ∷ ("13-lancret-helix.svg"               , svg13-Lancret)
  ∷ ("14-spherical-loxodrome.svg"         , svg14-Loxodrome)
  ∷ ("15-conical-spiral.svg"              , svg15-Conical)
  ∷ ("16-toroidal-knot.svg"               , svg16-TorusKnot)
  ∷ ("17-dna-double-helix.svg"            , svg17-DNA)
  ∷ ("18-superhelix.svg"                  , svg18-Superhelix)
  ∷ ("19-lie-multifrequency.svg"          , svg19-LieMulti)
  ∷ ("20-hopf-fibration.svg"              , svg20-Hopf)
  ∷ ("21-hilbert-schoenberg.svg"          , svg21-Schoenberg)
  ∷ ("22-brownian-helix.svg"              , svg22-Brownian)
  ∷ ("23-quantum-unitary.svg"             , svg23-Quantum)
  ∷ ("24-godel-ctc.svg"                   , svg24-GodelCTC)
  ∷ ("25-riemann-zeta.svg"                , svg25-RiemannZeta)
  ∷ ("26-curlicue-gauss.svg"              , svg26-Curlicue)
  ∷ ("27-sacks-prime.svg"                 , svg27-Sacks)
  ∷ ("28-poincare-limit-cycle.svg"        , svg28-LimitCycle)
  ∷ ("29-kerr-ergosphere.svg"             , svg29-Kerr)
  ∷ ("30-beltrami-abc-flow.svg"           , svg30-Beltrami)
  ∷ ("31-klein-sails-hyperbolic.svg"      , svg31-KleinSails)
  ∷ ("32-lame-superellipse-spiral.svg"    , svg32-LameSuperellipse)
  ∷ ("33-padic-solenoid.svg"              , svg33-PadicSolenoid)
  ∷ ("34-sierpinski-arrowhead.svg"        , svg34-SierpinskiArrowhead)
  ∷ ("35-suslin-tree-ccc.svg"             , svg35-SuslinTree)
  ∷ ("36-godel-cantor-strange-loop.svg"   , svg36-GodelLawvere)
  ∷ ("37-taylor-microscopic-spiral.svg"   , svg37-TaylorSpiral)
  ∷ ("38-dirichlet-lseries-engine.svg"    , svg38-DirichletEngine)
  ∷ ("39-bsd-elliptic-storm-eye.svg"      , svg39-BSDElliptic)
  ∷ ("40-langlands-grand-unification.svg" , svg40-LanglandsUnification)
  ∷ ("vol6-thm5-noether-helical.svg"      , svgV-NoetherHelical)
  ∷ ("vol6-thm6-thurston-nil.svg"         , svgVI-ThurstonNil)
  ∷ []
