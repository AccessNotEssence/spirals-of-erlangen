{-# OPTIONS --safe --without-K #-}

-- | Pure Agda (--safe) Dynamic SVG Museum Rendering Engine.
--   Provides floating-point geometry, 3D/4D stereographic & isometric projections,
--   XML-safe typography & word wrapping, CSS/SMIL animations, and museum exhibit plaques.

module Render.SvgEngine where

open import Core.Prelude
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (primStringToList; primStringFromList; primStringEquality; primShowNat)
open import Agda.Builtin.Int using (Int)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Float public using
  ( Float
  ; primNatToFloat
  ; primIntToFloat
  ; primFloatRound
  ; primShowFloat
  ; primFloatPlus
  ; primFloatMinus
  ; primFloatTimes
  ; primFloatDiv
  ; primFloatPow
  ; primFloatNegate
  ; primFloatSqrt
  ; primFloatExp
  ; primFloatLog
  ; primFloatSin
  ; primFloatCos
  ; primFloatATan2
  ; primFloatSinh
  ; primFloatCosh
  ; primFloatTanh
  ; primFloatLess
  )

-- ============================================================================
-- 1. Floating-Point Arithmetic & Clean 2-Decimal Formatting
-- ============================================================================

infixl 6 _+f_ _-f_
infixl 7 _*f_ _/f_

_+f_ : Float → Float → Float
_+f_ = primFloatPlus

_-f_ : Float → Float → Float
_-f_ = primFloatMinus

_*f_ : Float → Float → Float
_*f_ = primFloatTimes

_/f_ : Float → Float → Float
_/f_ = primFloatDiv

negF : Float → Float
negF = primFloatNegate

_<f_ : Float → Float → Bool
_<f_ = primFloatLess

πF : Float
πF = 3.141592653589793

τF : Float
τF = 6.283185307179586

φF : Float
φF = 1.618033988749895

sechF : Float → Float
sechF u = 1.0 /f primFloatCosh u

-- Round to 2 decimal places so SVG path strings stay compact and readable.
fmtF : Float → String
fmtF x with primFloatRound (x *f 100.0)
... | just i  = primShowFloat (primIntToFloat i /f 100.0)
... | nothing = "0.0"

-- ============================================================================
-- 2. XML Escaping & Word-Wrapping for SVG Museum Plaques
-- ============================================================================

charIs : Char → String → Bool
charIs c s = primStringEquality (primStringFromList (c ∷ [])) s

escapeChar : Char → String
escapeChar c with charIs c "&"
... | true  = "&amp;"
... | false with charIs c "<"
...   | true  = "&lt;"
...   | false with charIs c ">"
...     | true  = "&gt;"
...     | false with charIs c "\""
...       | true  = "&quot;"
...       | false = primStringFromList (c ∷ [])

escapeChars : List Char → String
escapeChars []       = ""
escapeChars (c ∷ cs) = escapeChar c ++s escapeChars cs

xmlEscape : String → String
xmlEscape s = escapeChars (primStringToList s)

listLen : ∀ {A : Set} → List A → Nat
listLen []       = 0
listLen (_ ∷ xs) = suc (listLen xs)

reverseAcc : ∀ {A : Set} → List A → List A → List A
reverseAcc []       acc = acc
reverseAcc (x ∷ xs) acc = reverseAcc xs (x ∷ acc)

reverseList : ∀ {A : Set} → List A → List A
reverseList xs = reverseAcc xs []

splitWordsAux : List Char → List Char → List String
splitWordsAux [] []        = []
splitWordsAux [] (x ∷ xs)  = primStringFromList (reverseList (x ∷ xs)) ∷ []
splitWordsAux (c ∷ cs) cur with charIs c " "
... | false = splitWordsAux cs (c ∷ cur)
... | true  with cur
...   | []       = splitWordsAux cs []
...   | (x ∷ xs) = primStringFromList (reverseList (x ∷ xs)) ∷ splitWordsAux cs []

wordsOf : String → List String
wordsOf s = splitWordsAux (primStringToList s) []

strLen : String → Nat
strLen s = listLen (primStringToList s)

packLines : Nat → String → Nat → List String → List String
packLines _      _   zero    [] = []
packLines _      cur (suc _) [] = cur ∷ []
packLines maxCol _   zero    (w ∷ ws) =
  packLines maxCol w (strLen w) ws
packLines maxCol cur (suc n) (w ∷ ws) with maxCol < (suc n + 1 + strLen w)
... | true  = cur ∷ packLines maxCol w (strLen w) ws
... | false = packLines maxCol (cur ++s " " ++s w) (suc n + 1 + strLen w) ws

wrapText : Nat → String → List String
wrapText maxCol s = packLines maxCol "" 0 (wordsOf s)

splitNewlinesAux : List Char → List Char → List String
splitNewlinesAux [] []        = []
splitNewlinesAux [] (x ∷ xs)  = primStringFromList (reverseList (x ∷ xs)) ∷ []
splitNewlinesAux (c ∷ cs) cur with charIs c "\n"
... | false = splitNewlinesAux cs (c ∷ cur)
... | true  with cur
...   | []       = splitNewlinesAux cs []
...   | (x ∷ xs) = primStringFromList (reverseList (x ∷ xs)) ∷ splitNewlinesAux cs []

splitNewlines : String → List String
splitNewlines s = splitNewlinesAux (primStringToList s) []

wrapSingleFormulaLine : Nat → String → List String
wrapSingleFormulaLine maxCol line with maxCol < strLen line
... | false = line ∷ []
... | true  = wrapText maxCol line

wrapFormulaLines : Nat → List String → List String
wrapFormulaLines _      []       = []
wrapFormulaLines maxCol (l ∷ ls) = wrapSingleFormulaLine maxCol l ++ wrapFormulaLines maxCol ls

wrapFormula : Nat → String → List String
wrapFormula maxCol s = wrapFormulaLines maxCol (splitNewlines s)

renderTextLines : Float → Float → Float → String → String → List String → String
renderTextLines _ _  _  _    _     []       = ""
renderTextLines x y₀ dy size color (l ∷ ls) =
  "<text x=\"" ++s fmtF x ++s "\" y=\"" ++s fmtF y₀ ++s
  "\" fill=\"" ++s color ++s "\" font-size=\"" ++s size ++s
  "\" font-family=\"'Segoe UI', system-ui, -apple-system, sans-serif\">" ++s
  xmlEscape l ++s "</text>\n" ++s
  renderTextLines x (y₀ +f dy) dy size color ls

renderMonoLines : Float → Float → Float → String → String → List String → String
renderMonoLines _ _  _  _    _     []       = ""
renderMonoLines x y₀ dy size color (l ∷ ls) =
  "<text xml:space=\"preserve\" x=\"" ++s fmtF x ++s "\" y=\"" ++s fmtF y₀ ++s
  "\" fill=\"" ++s color ++s "\" font-size=\"" ++s size ++s
  "\" font-weight=\"600\" font-family=\"'Consolas', 'Courier New', monospace\">" ++s
  xmlEscape l ++s "</text>\n" ++s
  renderMonoLines x (y₀ +f dy) dy size color ls

-- ============================================================================
-- 3. 2D / 3D / 4D Projections & Parametric Curve Sampling
-- ============================================================================

Pt2 : Set
Pt2 = Float × Float

Pt3 : Set
Pt3 = Float × (Float × Float)

Pt4 : Set
Pt4 = (Float × Float) × (Float × Float)

-- Stage center for the mathematical visualization panel (left 510px of 840x480 card)
stageCX : Float
stageCX = 266.0

stageCY : Float
stageCY = 242.0

-- Convert math coordinates (x right, y up) to SVG screen coordinates (x right, y down)
toScreen : Pt2 → Pt2
toScreen (x , y) = (stageCX +f x , stageCY -f y)

-- Isometric 3D projection: x forward-left, y forward-right, z vertical up
iso3D : Pt3 → Pt2
iso3D (x , (y , z)) =
  let sx = (x *f 0.82) -f (y *f 0.58)
      sy = z +f ((x *f 0.26) +f (y *f 0.30))
  in (sx , sy)

-- Stereographic 4D -> 3D -> 2D projection from S^3 / R^4
stereo4D : Float → Pt4 → Pt2
stereo4D cam ((x₁ , x₂) , (x₃ , x₄)) =
  let denom = cam -f x₄
      s     = if denom <f 0.25 then 4.0 else (1.0 /f denom)
  in iso3D (x₁ *f s , (x₂ *f s , x₃ *f s))

-- Sample N+1 points along t ∈ [t₀, t₁]
sampleIndices : Nat → List Nat
sampleIndices zero    = zero ∷ []
sampleIndices (suc n) = sampleIndicesAcc zero (suc n)
  where
    sampleIndicesAcc : Nat → Nat → List Nat
    sampleIndicesAcc k zero    = k ∷ []
    sampleIndicesAcc k (suc m) = k ∷ sampleIndicesAcc (suc k) m

sampleCurve : Nat → Float → Float → (Float → Pt2) → List Pt2
sampleCurve steps t₀ t₁ f =
  let nF = primNatToFloat steps
      dt = (t₁ -f t₀) /f nF
  in mapList (λ k → toScreen (f (t₀ +f (primNatToFloat k *f dt)))) (sampleIndices steps)

pointsToPathD : List Pt2 → String
pointsToPathD [] = ""
pointsToPathD ((x , y) ∷ pts) =
  "M " ++s fmtF x ++s " " ++s fmtF y ++s rest pts
  where
    rest : List Pt2 → String
    rest []              = ""
    rest ((px , py) ∷ r) = " L " ++s fmtF px ++s " " ++s fmtF py ++s rest r

-- ============================================================================
-- 4. SVG Primitives, Grids, Animations, and Museum Exhibit Card Frame
-- ============================================================================

record Palette : Set where
  constructor mkPalette
  field
    primary   : String
    secondary : String
    badgeBg   : String

vol1Palette : Palette
vol1Palette = mkPalette "#fbbf24" "#38bdf8" "#451a03"

vol2Palette : Palette
vol2Palette = mkPalette "#22d3ee" "#a78bfa" "#083344"

vol3Palette : Palette
vol3Palette = mkPalette "#c084fc" "#f472b6" "#3b0764"

vol4Palette : Palette
vol4Palette = mkPalette "#34d399" "#60a5fa" "#064e3b"

vol5Palette : Palette
vol5Palette = mkPalette "#f43f5e" "#fbbf24" "#4c0519"

vol6Palette : Palette
vol6Palette = mkPalette "#fbbf24" "#38bdf8" "#422006"

vol7Palette : Palette
vol7Palette = mkPalette "#fb923c" "#38bdf8" "#431407"

vol8Palette : Palette
vol8Palette = mkPalette "#14b8a6" "#facc15" "#042f2e"

vol9Palette : Palette
vol9Palette = mkPalette "#f59e0b" "#22d3ee" "#3b1d06"

svgCircle : Float → Float → Float → String → String → String → String
svgCircle cx cy r stroke fill extra =
  "<circle cx=\"" ++s fmtF cx ++s "\" cy=\"" ++s fmtF cy ++s "\" r=\"" ++s fmtF r ++s
  "\" stroke=\"" ++s stroke ++s "\" fill=\"" ++s fill ++s "\" " ++s extra ++s "/>\n"

svgLine : Float → Float → Float → Float → String → String → String
svgLine x₁ y₁ x₂ y₂ stroke extra =
  "<line x1=\"" ++s fmtF x₁ ++s "\" y1=\"" ++s fmtF y₁ ++s
  "\" x2=\"" ++s fmtF x₂ ++s "\" y2=\"" ++s fmtF y₂ ++s
  "\" stroke=\"" ++s stroke ++s "\" " ++s extra ++s "/>\n"

polarGrid2D : String
polarGrid2D =
  concatStr
    ( svgCircle stageCX stageCY 45.0  "#1e293b" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
    ∷ svgCircle stageCX stageCY 90.0  "#1e293b" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
    ∷ svgCircle stageCX stageCY 135.0 "#1e293b" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
    ∷ svgCircle stageCX stageCY 180.0 "#1e293b" "none" "stroke-width=\"1\""
    ∷ svgLine 66.0 stageCY 466.0 stageCY "#1e293b" "stroke-width=\"1\""
    ∷ svgLine stageCX 42.0 stageCX 442.0 "#1e293b" "stroke-width=\"1\""
    ∷ svgLine 125.0 101.0 407.0 383.0 "#152033" "stroke-width=\"1\""
    ∷ svgLine 125.0 383.0 407.0 101.0 "#152033" "stroke-width=\"1\""
    ∷ [] )

axesGrid3D : String
axesGrid3D =
  let (ox , oy) = toScreen (iso3D (0.0 , (0.0 , 0.0)))
      (xx , xy) = toScreen (iso3D (175.0 , (0.0 , 0.0)))
      (yx , yy) = toScreen (iso3D (0.0 , (175.0 , 0.0)))
      (zx , zy) = toScreen (iso3D (0.0 , (0.0 , 175.0)))
      (znx , zny) = toScreen (iso3D (0.0 , (0.0 , -165.0)))
  in concatStr
       ( svgCircle stageCX stageCY 180.0 "#131c2e" "none" "stroke-width=\"1\" stroke-dasharray=\"4 4\""
       ∷ svgLine znx zny zx zy "#25344d" "stroke-width=\"1.2\" stroke-dasharray=\"4 3\""
       ∷ svgLine ox oy xx xy "#1e293b" "stroke-width=\"1.2\""
       ∷ svgLine ox oy yx yy "#1e293b" "stroke-width=\"1.2\""
       ∷ "<text x=\"" ++s fmtF (zx +f 6.0) ++s "\" y=\"" ++s fmtF (zy +f 4.0) ++s "\" fill=\"#64748b\" font-size=\"11\" font-family=\"monospace\">z</text>\n"
       ∷ "<text x=\"" ++s fmtF (xx +f 5.0) ++s "\" y=\"" ++s fmtF (xy +f 4.0) ++s "\" fill=\"#64748b\" font-size=\"11\" font-family=\"monospace\">x</text>\n"
       ∷ "<text x=\"" ++s fmtF (yx -f 12.0) ++s "\" y=\"" ++s fmtF (yy +f 4.0) ++s "\" fill=\"#64748b\" font-size=\"11\" font-family=\"monospace\">y</text>\n"
       ∷ [] )

-- Animated primary curve + glowing orbiting phase particle
animatedCurveSVG : String → String → String → String → String
animatedCurveSVG pathD color glowId dur with primStringEquality pathD ""
... | true  = ""
... | false = concatStr
    ( "<path d=\"" ++s pathD ++s "\" fill=\"none\" stroke=\"" ++s color ++s
      "\" stroke-width=\"5.5\" stroke-opacity=\"0.18\" stroke-linecap=\"round\" stroke-linejoin=\"round\"/>\n"
    ∷ "<path class=\"spiral-draw\" pathLength=\"1000\" d=\"" ++s pathD ++s
      "\" fill=\"none\" stroke=\"" ++s color ++s
      "\" stroke-width=\"2.4\" stroke-linecap=\"round\" stroke-linejoin=\"round\" filter=\"url(#" ++s glowId ++s ")\"/>\n"
    ∷ "<circle r=\"4.5\" fill=\"#ffffff\" stroke=\"" ++s color ++s "\" stroke-width=\"2\" filter=\"url(#" ++s glowId ++s ")\">"
    ∷ "<animateMotion dur=\"" ++s dur ++s "\" repeatCount=\"indefinite\" path=\"" ++s pathD ++s "\"/>"
    ∷ "</circle>\n"
    ∷ [] )

staticSubCurveSVG : String → String → String → String
staticSubCurveSVG pathD color extra with primStringEquality pathD ""
... | true  = ""
... | false =
  "<path d=\"" ++s pathD ++s "\" fill=\"none\" stroke=\"" ++s color ++s "\" " ++s extra ++s "/>\n"

-- Complete 880x504 Museum Exhibit Card with animated stage + multi-line equation plaque
renderExhibitCard : SpiralExhibitMeta → Palette → String → String → String
renderExhibitCard meta pal gridSvg stageBodySvg =
  let open SpiralExhibitMeta meta
      open Palette pal
      glowId     = "glow-" ++s exhibitNo
      eqClipId   = "eq-clip-" ++s exhibitNo
      badgeLabel = if primStringEquality volume "Vol. VI · Theorem Set"
                   then (volume ++s " " ++s exhibitNo)
                   else (volume ++s " · #" ++s exhibitNo)
      rawBadgeW  = 28.0 +f (primNatToFloat (strLen badgeLabel) *f 6.8)
      badgeW     = if rawBadgeW <f 172.0 then 172.0 else (if 296.0 <f rawBadgeW then 296.0 else rawBadgeW)
      titleLines = wrapText 29 title
      discLines  = wrapText 42 (discoverers ++s " (" ++s year ++s ")")
      eqLines    = wrapFormula 38 formulaDisplay
      eqLineCnt  = listLen eqLines
      eqBoxH     = 27.0 +f (primNatToFloat (if eqLineCnt < 1 then 1 else eqLineCnt) *f 15.5)
      noteLines  = wrapText 45 historicalNote
      discY      = 124.0 +f (primNatToFloat (listLen titleLines) *f 21.5)
      eqBoxY     = discY +f 19.0 +f (primNatToFloat (listLen discLines) *f 15.0)
      noteHdrY   = eqBoxY +f eqBoxH +f 17.0
  in concatStr
    ( "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 880 504\" width=\"880\" height=\"504\">\n"
    ∷ "<defs>\n"
    ∷ "  <radialGradient id=\"bg-" ++s exhibitNo ++s "\" cx=\"32%\" cy=\"50%\" r=\"65%\">\n"
    ∷ "    <stop offset=\"0%\" stop-color=\"#0f172a\"/>\n"
    ∷ "    <stop offset=\"100%\" stop-color=\"#050811\"/>\n"
    ∷ "  </radialGradient>\n"
    ∷ "  <filter id=\"" ++s glowId ++s "\" x=\"-25%\" y=\"-25%\" width=\"150%\" height=\"150%\">\n"
    ∷ "    <feGaussianBlur stdDeviation=\"2.6\" result=\"blur\"/>\n"
    ∷ "    <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "  </filter>\n"
    ∷ "  <clipPath id=\"stage-clip-" ++s exhibitNo ++s "\"><rect x=\"22\" y=\"22\" width=\"488\" height=\"460\" rx=\"14\"/></clipPath>\n"
    ∷ "  <clipPath id=\"" ++s eqClipId ++s "\"><rect x=\"545\" y=\"" ++s fmtF eqBoxY ++s "\" width=\"294\" height=\"" ++s fmtF eqBoxH ++s "\" rx=\"8\"/></clipPath>\n"
    ∷ "  <style>\n"
    ∷ "    .spiral-draw { stroke-dasharray: 1000; stroke-dashoffset: 1000; animation: draw-" ++s exhibitNo ++s " 7s ease-in-out infinite; }\n"
    ∷ "    .pulse-node { animation: pulse-" ++s exhibitNo ++s " 2.8s ease-in-out infinite; }\n"
    ∷ "    @keyframes draw-" ++s exhibitNo ++s " { 0% { stroke-dashoffset: 1000; opacity: 0.35; } 62% { stroke-dashoffset: 0; opacity: 1; } 88% { stroke-dashoffset: 0; opacity: 1; } 100% { stroke-dashoffset: 0; opacity: 0.45; } }\n"
    ∷ "    @keyframes pulse-" ++s exhibitNo ++s " { 0%, 100% { opacity: 0.55; } 50% { opacity: 1; } }\n"
    ∷ "  </style>\n"
    ∷ "</defs>\n"
    -- Outer museum frame
    ∷ "<rect width=\"880\" height=\"504\" rx=\"18\" fill=\"url(#bg-" ++s exhibitNo ++s ")\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n"
    -- Left visual stage border
    ∷ "<rect x=\"22\" y=\"22\" width=\"488\" height=\"460\" rx=\"14\" fill=\"#070b15\" stroke=\"#172033\" stroke-width=\"1\"/>\n"
    ∷ "<g clip-path=\"url(#stage-clip-" ++s exhibitNo ++s ")\">\n"
    ∷ gridSvg
    ∷ stageBodySvg
    ∷ "</g>\n"
    -- Right museum plaque (332px wide, inner column x = 544..840 = 296px)
    ∷ "<rect x=\"526\" y=\"22\" width=\"332\" height=\"460\" rx=\"14\" fill=\"#0b1120\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n"
    ∷ "<rect x=\"526\" y=\"22\" width=\"332\" height=\"5\" rx=\"2.5\" fill=\"" ++s primary ++s "\"/>\n"
    -- Volume & Exhibit pill
    ∷ "<rect x=\"544\" y=\"40\" width=\"" ++s fmtF badgeW ++s "\" height=\"24\" rx=\"12\" fill=\"" ++s badgeBg ++s "\" stroke=\"" ++s primary ++s "\" stroke-opacity=\"0.55\" stroke-width=\"1\"/>\n"
    ∷ "<text x=\"556\" y=\"56\" fill=\"" ++s primary ++s "\" font-size=\"10.5\" font-weight=\"700\" letter-spacing=\"0.35\" font-family=\"'Segoe UI', system-ui, sans-serif\">"
      ++s xmlEscape badgeLabel ++s "</text>\n"
    -- Exhibit title
    ∷ renderTextLines 544.0 89.0 21.5 "17.0" "#f8fafc" titleLines
    -- Discoverers & date
    ∷ "<text x=\"544\" y=\"" ++s fmtF (discY -f 4.0) ++s "\" fill=\"#64748b\" font-size=\"10\" font-weight=\"700\" letter-spacing=\"1.1\" font-family=\"'Segoe UI', sans-serif\">DISCOVERED BY</text>\n"
    ∷ renderTextLines 544.0 (discY +f 13.0) 15.0 "11.8" "#cbd5e1" discLines
    -- Multi-line Canonical Formula Box
    ∷ "<rect x=\"544\" y=\"" ++s fmtF eqBoxY ++s "\" width=\"296\" height=\"" ++s fmtF eqBoxH ++s "\" rx=\"8\" fill=\"#060913\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n"
    ∷ "<g clip-path=\"url(#" ++s eqClipId ++s ")\">\n"
    ∷ "<text x=\"555\" y=\"" ++s fmtF (eqBoxY +f 14.5) ++s "\" fill=\"#64748b\" font-size=\"9.5\" font-weight=\"700\" letter-spacing=\"1\" font-family=\"monospace\">CANONICAL EQUATION</text>\n"
    ∷ renderMonoLines 555.0 (eqBoxY +f 31.5) 15.5 "10.8" primary eqLines
    ∷ "</g>\n"
    -- Historical Discovery Footnote
    ∷ "<text x=\"544\" y=\"" ++s fmtF noteHdrY ++s "\" fill=\"#64748b\" font-size=\"10\" font-weight=\"700\" letter-spacing=\"1.1\" font-family=\"'Segoe UI', sans-serif\">HISTORICAL FOOTNOTE</text>\n"
    ∷ renderTextLines 544.0 (noteHdrY +f 16.0) 15.0 "11.2" "#94a3b8" noteLines
    -- Footer verification stamp
    ∷ "<line x1=\"544\" y1=\"446\" x2=\"840\" y2=\"446\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n"
    ∷ "<circle cx=\"551\" cy=\"463\" r=\"3.5\" fill=\"#22c55e\"/>\n"
    ∷ "<text x=\"561\" y=\"467\" fill=\"#94a3b8\" font-size=\"10.2\" font-family=\"'Consolas', monospace\">Agda 2.8 · Arend 1.10 · Lean 4.8</text>\n"
    ∷ "</svg>\n"
    ∷ [] )
