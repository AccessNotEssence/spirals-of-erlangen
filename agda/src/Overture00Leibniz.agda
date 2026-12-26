{-# OPTIONS --safe --without-K #-}

-- | Overture #00: Gottfried Wilhelm Leibniz's 1712 Epigraph —
--   Character-Level Arithmetic Encoding, Exact Discrete Fourier Transform (DFT) Epicycles,
--   Constructive Sequence Invariants, Deep-Space Animated SVG & Acoustic Spectrum.
--
--   "Musica est exercitium arithmeticae occultum nescientis se numerare animi."
--   "Music is a hidden arithmetic exercise of the soul, which does not know that it is counting."
--     — Gottfried Wilhelm Leibniz, letter to Christian Goldbach (April 17, 1712)

module Overture00Leibniz where

open import Core.Prelude
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.String using (primStringToList; primStringFromList; primStringEquality; primShowNat)
open import Render.SvgEngine

-- ============================================================================
-- 1. Bilingual Epigraph Texts & Constructive Arithmetic Encoding (--safe)
-- ============================================================================

leibnizLatinEpigraph : String
leibnizLatinEpigraph =
  "Musica est exercitium arithmeticae occultum nescientis se numerare animi."

leibnizEnglishEpigraph : String
leibnizEnglishEpigraph =
  "Music is a hidden arithmetic exercise of the soul, which does not know that it is counting."

leibnizChars : List Char
leibnizChars = primStringToList leibnizEnglishEpigraph

leibnizCharCount : Nat
leibnizCharCount = listLen leibnizChars

-- Constructive verification: the English epigraph has exact length N = 91 characters
-- (including spaces, comma, and final period), with first code 'M' = 77 and final '.' = 46.
leibniz-epigraph-length-91 : leibnizCharCount ≡ 91
leibniz-epigraph-length-91 = refl

-- Pure --safe ASCII encoder compatible with Agda 2.8's JavaScript backend
-- (where `jAgda.Agda.Builtin.Char.primCharToNat` is unimplemented in JS runtime,
-- whereas `Agda.Builtin.String` primitives execute natively in both kernel and JS).
private
  lookupCharOffset : Char → Nat → List Char → Maybe Nat
  lookupCharOffset _ _    []       = nothing
  lookupCharOffset c base (x ∷ xs)
    with primStringEquality (primStringFromList (c ∷ [])) (primStringFromList (x ∷ []))
  ... | true  = just base
  ... | false = lookupCharOffset c (suc base) xs

asciiCodeOf : Char → Nat
asciiCodeOf c with charIs c " "
... | true  = 32
... | false with charIs c ","
...   | true  = 44
...   | false with charIs c "."
...     | true  = 46
...     | false with lookupCharOffset c 97 (primStringToList "abcdefghijklmnopqrstuvwxyz")
...       | just n  = n
...       | nothing with lookupCharOffset c 65 (primStringToList "ABCDEFGHIJKLMNOPQRSTUVWXYZ")
...         | just n  = n
...         | nothing = 63

leibnizFirstCode : List Char → Nat
leibnizFirstCode []      = 0
leibnizFirstCode (c ∷ _) = asciiCodeOf c

leibniz-starts-with-M-77 : leibnizFirstCode leibnizChars ≡ 77
leibniz-starts-with-M-77 = refl

-- ============================================================================
-- 2. Polar-Spiral Character Embedding z_j = r(c_j, j) · exp(2πi j / N)
-- ============================================================================

record CharSample : Set where
  constructor mkCharSample
  field
    idxNat  : Nat
    codeNat : Nat
    isSpace : Bool
    charStr : String
    radF    : Float
    angF    : Float
    zx      : Float
    zy      : Float

private
  -- Map ASCII codepoint to alphabetic / punctuation radial altitude (px)
  charBaseRadius : Nat → Float
  charBaseRadius code with code < 33
  ... | true  = 44.0   -- Space ' ' (ASCII 32): word-boundary inner sanctuary rest ring
  ... | false with code < 60
  ...   | true  = 68.0 -- Comma ',' (44) & period '.' (46): syntactic cadence ring
  ...   | false with code < 96
  ...     | true  = 96.0 +f (3.25 *f primNatToFloat (code - 64)) -- Uppercase 'A'..'Z'
  ...     | false = 96.0 +f (3.25 *f primNatToFloat (code - 96)) -- Lowercase 'a'..'z'

  buildSamplesAux : Nat → Float → List Char → List CharSample
  buildSamplesAux _ _  []       = []
  buildSamplesAux j nF (c ∷ cs) =
    let code   = asciiCodeOf c
        jF     = primNatToFloat j
        -- Gentle outward Archimedean spiral envelope (0.72 → 1.06) across the 91 characters
        grow   = 0.72 +f (0.34 *f (jF /f nF))
        r      = grow *f charBaseRadius code
        -- Clockwise from 12 o'clock (π/2 - 2π j / N) so "Music..." reads naturally around the dial
        θ      = (0.5 *f πF) -f ((τF *f jF) /f nF)
        sp     = code < 33
        s      = primStringFromList (c ∷ [])
    in mkCharSample j code sp s r θ (r *f primFloatCos θ) (r *f primFloatSin θ)
       ∷ buildSamplesAux (suc j) nF cs

leibnizSamples : List CharSample
leibnizSamples = buildSamplesAux 0 (primNatToFloat leibnizCharCount) leibnizChars

-- ============================================================================
-- 3. Exact Complex Discrete Fourier Transform (DFT):
--      X_k = (1 / N) ∑_{j=0}^{N-1} z_j · exp(-2πi k j / N)
-- ============================================================================

record DFTMode : Set where
  constructor mkDFTMode
  field
    freqK : Float   -- Signed integer harmonic wave number k
    reX   : Float   -- Re(X_k)
    imX   : Float   -- Im(X_k)
    mag   : Float   -- |X_k|
    phase : Float   -- arg(X_k) ∈ [-π, π]

private
  dftAccum : Float → Float → Float → Float → List CharSample → Pt2
  dftAccum _  _  accRe accIm []       = (accRe , accIm)
  dftAccum kF nF accRe accIm (s ∷ ss) =
    let open CharSample s
        φ   = (τF *f kF *f primNatToFloat idxNat) /f nF
        cs  = primFloatCos φ
        sn  = primFloatSin φ
        -- (zx + i zy) * (cos φ - i sin φ)
        dRe = (zx *f cs) +f (zy *f sn)
        dIm = (zy *f cs) -f (zx *f sn)
    in dftAccum kF nF (accRe +f dRe) (accIm +f dIm) ss

computeDFTMode : Float → DFTMode
computeDFTMode kF =
  let nF          = primNatToFloat leibnizCharCount
      (sRe , sIm) = dftAccum kF nF 0.0 0.0 leibnizSamples
      re          = sRe /f nF
      im          = sIm /f nF
      m           = primFloatSqrt ((re *f re) +f (im *f im))
      ph          = primFloatATan2 im re
  in mkDFTMode kF re im m ph

-- Interleaved harmonic order 0, +1, -1, +2, -2, ..., +22, -22 (45 complex DFT epicycles!)
-- Ordering from low wave-number macro-orbits to fine calligraphy harmonics makes the
-- telescoping Ptolemaic epicycle tower visually clear and mathematically canonical.
private
  interleavedFreqsAux : Nat → List DFTMode
  interleavedFreqsAux zero    = []
  interleavedFreqsAux (suc m) =
    let kPos = primNatToFloat (suc m)
        kNeg = negF kPos
    in computeDFTMode kPos ∷ computeDFTMode kNeg ∷ interleavedFreqsAux m

  reverseModesAcc : List DFTMode → List DFTMode → List DFTMode
  reverseModesAcc acc []       = acc
  reverseModesAcc acc (x ∷ xs) = reverseModesAcc (x ∷ acc) xs

-- 45 exact complex DFT modes: k = 0, +1, -1, +2, -2, ..., +22, -22
leibnizDFTModes : List DFTMode
leibnizDFTModes =
  computeDFTMode 0.0 ∷ reverseModesAcc [] (interleavedFreqsAux 22)

-- Positive-frequency DFT modes k = 1 .. 16 for spectrum bar visualization & AudioSynth voices
leibnizPositiveModes16 : List DFTMode
leibnizPositiveModes16 =
  mapList (λ i → computeDFTMode (primNatToFloat (suc i))) (sampleIndices 15)

-- Evaluate inverse DFT continuous epicycle curve γ(u) = ∑ X_k · exp(+2πi k u) for u ∈ [0, 1]
private
  evalEpicyclesAcc : Float → Float → Float → List DFTMode → Pt2
  evalEpicyclesAcc _ ax ay []       = (ax , ay)
  evalEpicyclesAcc u ax ay (m ∷ ms) =
    let open DFTMode m
        φ   = τF *f freqK *f u
        cs  = primFloatCos φ
        sn  = primFloatSin φ
        -- (reX + i imX) * (cos φ + i sin φ)
        dx  = (reX *f cs) -f (imX *f sn)
        dy  = (reX *f sn) +f (imX *f cs)
    in evalEpicyclesAcc u (ax +f dx) (ay +f dy) ms

leibnizFourierPt : Float → Pt2
leibnizFourierPt u = evalEpicyclesAcc u 0.0 0.0 leibnizDFTModes

-- ============================================================================
-- 4. Metadata Record for Overture #00 (Consumed by AudioSynth & Docs)
-- ============================================================================

meta00-LeibnizOverture : SpiralExhibitMeta
meta00-LeibnizOverture = record
  { exhibitNo      = "00"
  ; slug           = "00-leibniz-overture"
  ; title          = "Leibniz's Hidden Arithmetic Fourier Overture"
  ; discoverers    = "Gottfried Wilhelm Leibniz & Jean-Baptiste Joseph Fourier"
  ; year           = "1712 / 1822"
  ; volume         = "Overture · Epigraph"
  ; formulaDisplay =
      "c_j = ord(S[j]) ,  z_j = r(c_j, j)·exp(iθ_j)  (N = 91)\n" ++s
      "X_k = (1/N) ∑_{j=0}^{N-1} z_j·exp(-2πikj/N) ,  γ(t) = ∑ X_k·e^{2πikt}"
  ; historicalNote =
      "In his April 17, 1712 letter to Christian Goldbach, Leibniz defined music as an unconscious arithmetic exercise of the soul. Encoding all 91 characters of his sentence into complex Discrete Fourier Transform epicycles turns his words directly into orbital geometry and harmonic sound."
  }

-- ============================================================================
-- 5. Deep-Space Animated SVG Masterpiece: `00-leibniz-overture.svg` (960 x 540)
-- ============================================================================

private
  ovCX : Float
  ovCX = 276.0

  ovCY : Float
  ovCY = 272.0

  toOvScreen : Pt2 → Pt2
  toOvScreen (x , y) = (ovCX +f x , ovCY -f y)

  -- Render all 91 discrete character nodes + selected outer rim character glyphs
  renderCharNodes : List CharSample → String
  renderCharNodes []       = ""
  renderCharNodes (s ∷ ss) =
    let open CharSample s
        (sx , sy) = toOvScreen (zx , zy)
        dotColor  = if isSpace then "#a78bfa" else "#fde68a"
        dotR      = if isSpace then "2.2" else "2.5"
        -- Label every letter subtly around the outer rim at 1.11 * radF so the sentence is legible!
        lx        = ovCX +f (1.13 *f zx)
        ly        = (ovCY -f (1.13 *f zy)) +f 3.0
        glyph     = if isSpace
                    then svgLine ovCX ovCY sx sy "#312e81" "stroke-width=\"0.7\" stroke-opacity=\"0.45\" stroke-dasharray=\"2 3\""
                    else ("<text x=\"" ++s fmtF lx ++s "\" y=\"" ++s fmtF ly ++s
                          "\" text-anchor=\"middle\" fill=\"#94a3b8\" fill-opacity=\"0.78\" font-size=\"8.2\" font-family=\"'Consolas', monospace\">" ++s
                          xmlEscape charStr ++s "</text>\n")
    in glyph ++s
       "<circle cx=\"" ++s fmtF sx ++s "\" cy=\"" ++s fmtF sy ++s "\" r=\"" ++s dotR ++s
       "\" fill=\"" ++s dotColor ++s "\" fill-opacity=\"0.88\"/>\n" ++s
       renderCharNodes ss

  -- Render telescoping Ptolemaic-Fourier epicycle circles & rotor vectors at snapshot u₀
  renderEpicycleChain : Nat → Float → Float → Float → List DFTMode → String
  renderEpicycleChain zero    _  _  _  _        = ""
  renderEpicycleChain _       _  _  _  []       = ""
  renderEpicycleChain (suc n) u₀ cx cy (m ∷ ms) =
    let open DFTMode m
        φ         = τF *f freqK *f u₀
        dx        = (reX *f primFloatCos φ) -f (imX *f primFloatSin φ)
        dy        = (reX *f primFloatSin φ) +f (imX *f primFloatCos φ)
        nx        = cx +f dx
        ny        = cy +f dy
        (scx , scy) = toOvScreen (cx , cy)
        (snx , sny) = toOvScreen (nx , ny)
        drawRing  = if 3.2 <f mag
                    then svgCircle scx scy mag "#38bdf8" "none" "stroke-width=\"0.9\" stroke-opacity=\"0.34\" stroke-dasharray=\"3 2\""
                    else ""
        arm       = svgLine scx scy snx sny "#fbbf24" "stroke-width=\"1.25\" stroke-opacity=\"0.78\""
        joint     = "<circle cx=\"" ++s fmtF snx ++s "\" cy=\"" ++s fmtF sny ++s "\" r=\"1.9\" fill=\"#22d3ee\"/>\n"
    in drawRing ++s arm ++s joint ++s renderEpicycleChain n u₀ nx ny ms

  -- Render 16 live DFT harmonic magnitude bars |X_k| (k = 1 .. 16) in the right plaque
  renderSpectrumBars : Nat → List DFTMode → String
  renderSpectrumBars _ []       = ""
  renderSpectrumBars i (m ∷ ms) =
    let open DFTMode m
        iF     = primNatToFloat i
        bx     = 580.0 +f (iF *f 21.2)
        rawH   = mag *f 2.85
        barH   = if 68.0 <f rawH then 68.0 else (if rawH <f 4.0 then 4.0 else rawH)
        by     = 448.0 -f barH
        col    = if i < 6 then "#f59e0b" else "#22d3ee"
        kLbl   = primShowNat (suc i)
    in "<rect x=\"" ++s fmtF bx ++s "\" y=\"" ++s fmtF by ++s
       "\" width=\"13.5\" height=\"" ++s fmtF barH ++s "\" rx=\"3\" fill=\"" ++s col ++s "\" fill-opacity=\"0.86\"/>\n" ++s
       "<text x=\"" ++s fmtF (bx +f 6.7) ++s "\" y=\"461\" text-anchor=\"middle\" fill=\"#64748b\" font-size=\"8.2\" font-family=\"monospace\">" ++s
       kLbl ++s "</text>\n" ++s
       renderSpectrumBars (suc i) ms

svg00-LeibnizOverture : String
svg00-LeibnizOverture =
  let -- Sample 360 points along the continuous 45-mode Fourier epicycle curve u ∈ [0, 1]
      fourierPts = mapList
                     (λ k → toOvScreen (leibnizFourierPt (primNatToFloat k /f 360.0)))
                     (sampleIndices 360)
      fourierD   = pointsToPathD fourierPts
      uSnap      = 0.165
      tipScreen  = toOvScreen (leibnizFourierPt uSnap)
      epicycles  = renderEpicycleChain 23 uSnap 0.0 0.0 leibnizDFTModes
      latinLines = wrapText 48 ("\"" ++s leibnizLatinEpigraph ++s "\"")
      engLines   = wrapText 48 ("\"" ++s leibnizEnglishEpigraph ++s "\"")
  in concatStr
    ( "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 960 540\" width=\"960\" height=\"540\">\n"
    ∷ "<defs>\n"
    ∷ "  <radialGradient id=\"bg-ov00\" cx=\"30%\" cy=\"50%\" r=\"68%\">\n"
    ∷ "    <stop offset=\"0%\" stop-color=\"#101c3a\"/>\n"
    ∷ "    <stop offset=\"55%\" stop-color=\"#070c1a\"/>\n"
    ∷ "    <stop offset=\"100%\" stop-color=\"#03060d\"/>\n"
    ∷ "  </radialGradient>\n"
    ∷ "  <linearGradient id=\"fourier-grad\" x1=\"0%\" y1=\"0%\" x2=\"100%\" y2=\"100%\">\n"
    ∷ "    <stop offset=\"0%\" stop-color=\"#fde047\"/>\n"
    ∷ "    <stop offset=\"50%\" stop-color=\"#f59e0b\"/>\n"
    ∷ "    <stop offset=\"100%\" stop-color=\"#22d3ee\"/>\n"
    ∷ "  </linearGradient>\n"
    ∷ "  <filter id=\"glow-ov00\" x=\"-25%\" y=\"-25%\" width=\"150%\" height=\"150%\">\n"
    ∷ "    <feGaussianBlur stdDeviation=\"2.8\" result=\"blur\"/>\n"
    ∷ "    <feMerge><feMergeNode in=\"blur\"/><feMergeNode in=\"SourceGraphic\"/></feMerge>\n"
    ∷ "  </filter>\n"
    ∷ "  <clipPath id=\"ov00-stage-clip\"><rect x=\"20\" y=\"20\" width=\"512\" height=\"500\" rx=\"16\"/></clipPath>\n"
    ∷ "  <style>\n"
    ∷ "    .ov-draw { stroke-dasharray: 1000; stroke-dashoffset: 1000; animation: ovDraw 11s ease-in-out infinite; }\n"
    ∷ "    .ov-star { animation: ovTwinkle 3.6s ease-in-out infinite; }\n"
    ∷ "    .ov-rotor { transform-origin: 276px 272px; animation: ovSpin 36s linear infinite; }\n"
    ∷ "    @keyframes ovDraw { 0% { stroke-dashoffset: 1000; opacity: 0.35; } 68% { stroke-dashoffset: 0; opacity: 1; } 90% { stroke-dashoffset: 0; opacity: 1; } 100% { stroke-dashoffset: 0; opacity: 0.42; } }\n"
    ∷ "    @keyframes ovTwinkle { 0%, 100% { opacity: 0.35; } 50% { opacity: 0.95; } }\n"
    ∷ "    @keyframes ovSpin { from { transform: rotate(0deg); } to { transform: rotate(360deg); } }\n"
    ∷ "  </style>\n"
    ∷ "</defs>\n"
    -- Outer Deep-Space Sanctuary Frame
    ∷ "<rect width=\"960\" height=\"540\" rx=\"20\" fill=\"url(#bg-ov00)\" stroke=\"#1e293b\" stroke-width=\"1.5\"/>\n"
    -- Left Deep-Space Fourier Stage
    ∷ "<rect x=\"20\" y=\"20\" width=\"512\" height=\"500\" rx=\"16\" fill=\"#040812\" stroke=\"#172540\" stroke-width=\"1.2\"/>\n"
    ∷ "<g clip-path=\"url(#ov00-stage-clip)\">\n"
    -- Deep-space starfield accents
    ∷ "  <circle cx=\"62\" cy=\"68\" r=\"1.3\" fill=\"#e2e8f0\" class=\"ov-star\"/>\n"
    ∷ "  <circle cx=\"482\" cy=\"74\" r=\"1.5\" fill=\"#bae6fd\" class=\"ov-star\"/>\n"
    ∷ "  <circle cx=\"84\" cy=\"462\" r=\"1.2\" fill=\"#fde68a\" class=\"ov-star\"/>\n"
    ∷ "  <circle cx=\"468\" cy=\"452\" r=\"1.4\" fill=\"#c4b5fd\" class=\"ov-star\"/>\n"
    ∷ "  <circle cx=\"148\" cy=\"54\" r=\"1.0\" fill=\"#94a3b8\"/>\n"
    ∷ "  <circle cx=\"412\" cy=\"488\" r=\"1.1\" fill=\"#94a3b8\"/>\n"
    -- Concentric arithmetic coding reference rings (Space rest r≈40, Punctuation r≈64, Letters r≈110..185)
    ∷ svgCircle ovCX ovCY 42.0  "#312e81" "none" "stroke-width=\"1\" stroke-dasharray=\"3 3\""
    ∷ svgCircle ovCX ovCY 112.0 "#172554" "none" "stroke-width=\"1\" stroke-dasharray=\"4 4\""
    ∷ svgCircle ovCX ovCY 172.0 "#1e293b" "none" "stroke-width=\"1\""
    ∷ svgCircle ovCX ovCY 214.0 "#0f172a" "none" "stroke-width=\"1\" stroke-dasharray=\"2 4\" class=\"ov-rotor\""
    ∷ svgLine 42.0 ovCY 510.0 ovCY "#111c33" "stroke-width=\"1\""
    ∷ svgLine ovCX 42.0 ovCX 502.0 "#111c33" "stroke-width=\"1\""
    -- Stage Top Caption
    ∷ "  <text x=\"38\" y=\"46\" fill=\"#fde047\" font-size=\"10.2\" font-weight=\"700\" font-family=\"monospace\">OVERTURE #00 · 91-CHAR FOURIER EPICYCLE CALLIGRAPHY</text>\n"
    -- All 91 ASCII character nodes & outer rim letters
    ∷ renderCharNodes leibnizSamples
    -- Continuous 45-mode DFT reconstructed spiral calligraphy path + orbiting glowing stylus
    ∷ "  <path d=\"" ++s fourierD ++s "\" fill=\"none\" stroke=\"url(#fourier-grad)\" stroke-width=\"5.0\" stroke-opacity=\"0.16\" stroke-linecap=\"round\" stroke-linejoin=\"round\"/>\n"
    ∷ "  <path class=\"ov-draw\" pathLength=\"1000\" d=\"" ++s fourierD ++s "\" fill=\"none\" stroke=\"url(#fourier-grad)\" stroke-width=\"2.15\" stroke-linecap=\"round\" stroke-linejoin=\"round\" filter=\"url(#glow-ov00)\"/>\n"
    -- Telescoping Ptolemaic-Fourier Epicycle Tower & Highlighted Tip
    ∷ epicycles
    ∷ svgCircle (fst tipScreen) (snd tipScreen) 4.2 "#ffffff" "#f59e0b" "stroke-width=\"1.8\" filter=\"url(#glow-ov00)\""
    ∷ "  <circle r=\"4.6\" fill=\"#ffffff\" stroke=\"#22d3ee\" stroke-width=\"2\" filter=\"url(#glow-ov00)\">"
    ∷ "    <animateMotion dur=\"12s\" repeatCount=\"indefinite\" path=\"" ++s fourierD ++s "\"/>"
    ∷ "  </circle>\n"
    -- Stage Bottom Legend
    ∷ "  <text x=\"38\" y=\"486\" fill=\"#a78bfa\" font-size=\"9.6\" font-family=\"monospace\">● Inner violet nodes: 16 word-dividing spaces (ASCII 32)</text>\n"
    ∷ "  <text x=\"38\" y=\"503\" fill=\"#38bdf8\" font-size=\"9.6\" font-family=\"monospace\">◎ Cyan rings &amp; gold arms: 45 exact Agda DFT epicycles X_k</text>\n"
    ∷ "</g>\n"
    -- Right Museum Epigraph & Spectrum Plaque
    ∷ "<rect x=\"548\" y=\"20\" width=\"392\" height=\"500\" rx=\"16\" fill=\"#0a1020\" stroke=\"#1e293b\" stroke-width=\"1.2\"/>\n"
    ∷ "<rect x=\"548\" y=\"20\" width=\"392\" height=\"5\" rx=\"2.5\" fill=\"url(#fourier-grad)\"/>\n"
    -- Overture Badge
    ∷ "<rect x=\"568\" y=\"38\" width=\"264\" height=\"24\" rx=\"12\" fill=\"#3b1d06\" stroke=\"#f59e0b\" stroke-opacity=\"0.65\" stroke-width=\"1\"/>\n"
    ∷ "<text x=\"582\" y=\"54\" fill=\"#fbbf24\" font-size=\"10.4\" font-weight=\"700\" letter-spacing=\"0.4\" font-family=\"'Segoe UI', sans-serif\">OVERTURE #00 · ARITHMETIC OF THE SOUL</text>\n"
    -- Title & Attribution
    ∷ "<text x=\"568\" y=\"88\" fill=\"#f8fafc\" font-size=\"18.0\" font-weight=\"700\" font-family=\"'Segoe UI', system-ui, sans-serif\">Leibniz's Fourier Epigraph Spiral</text>\n"
    ∷ "<text x=\"568\" y=\"108\" fill=\"#94a3b8\" font-size=\"11.2\" font-family=\"'Segoe UI', sans-serif\">Gottfried Wilhelm Leibniz to Christian Goldbach (April 17, 1712)</text>\n"
    -- Bilingual Epigraph Sanctuary Box
    ∷ "<rect x=\"568\" y=\"122\" width=\"352\" height=\"132\" rx=\"10\" fill=\"#060a15\" stroke=\"#273654\" stroke-width=\"1\"/>\n"
    ∷ "<text x=\"580\" y=\"140\" fill=\"#f59e0b\" font-size=\"9.3\" font-weight=\"700\" letter-spacing=\"1\" font-family=\"monospace\">EPIGRAPH · LATIN ORIGINAL &amp; ENGLISH TRANSLATION</text>\n"
    ∷ renderTextLines 580.0 158.0 15.0 "11.3" "#fde68a" latinLines
    ∷ renderTextLines 580.0 198.0 15.0 "11.4" "#e2e8f0" engLines
    -- Canonical DFT Formula Box
    ∷ "<rect x=\"568\" y=\"266\" width=\"352\" height=\"78\" rx=\"10\" fill=\"#050811\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n"
    ∷ "<text x=\"580\" y=\"283\" fill=\"#64748b\" font-size=\"9.3\" font-weight=\"700\" letter-spacing=\"1\" font-family=\"monospace\">DISCRETE FOURIER TRANSFORM ENCODING (N = 91)</text>\n"
    ∷ "<text x=\"580\" y=\"302\" fill=\"#22d3ee\" font-size=\"10.5\" font-weight=\"600\" font-family=\"'Consolas', monospace\">z_j = r(ord(S[j]), j) · exp(i(π/2 - 2πj/91))</text>\n"
    ∷ "<text x=\"580\" y=\"319\" fill=\"#fbbf24\" font-size=\"10.5\" font-weight=\"600\" font-family=\"'Consolas', monospace\">X_k = (1/91) ∑_{j=0}^{90} z_j · exp(-2πikj/91)</text>\n"
    ∷ "<text x=\"580\" y=\"336\" fill=\"#e2e8f0\" font-size=\"10.5\" font-weight=\"600\" font-family=\"'Consolas', monospace\">γ(t) = ∑_{|k|≤22} X_k · exp(+2πikt) ,  t ∈ [0, 1]</text>\n"
    -- Live Agda-Evaluated DFT Spectrum Box
    ∷ "<rect x=\"568\" y=\"356\" width=\"352\" height=\"114\" rx=\"10\" fill=\"#060a15\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n"
    ∷ "<text x=\"580\" y=\"373\" fill=\"#64748b\" font-size=\"9.3\" font-weight=\"700\" letter-spacing=\"1\" font-family=\"monospace\">HARMONIC SPECTRUM |X_k| (MODES k = 1..16 → SPIRAL-00.MP3)</text>\n"
    ∷ renderSpectrumBars 0 leibnizPositiveModes16
    -- Footer Verification Stamp
    ∷ "<line x1=\"568\" y1=\"483\" x2=\"920\" y2=\"483\" stroke=\"#1e293b\" stroke-width=\"1\"/>\n"
    ∷ "<circle cx=\"576\" cy=\"499\" r=\"3.5\" fill=\"#22c55e\"/>\n"
    ∷ "<text x=\"587\" y=\"503\" fill=\"#94a3b8\" font-size=\"10.2\" font-family=\"'Consolas', monospace\">Computed directly in Agda 2.8 (--safe --without-K, 0 postulates)</text>\n"
    ∷ "</svg>\n"
    ∷ [] )
