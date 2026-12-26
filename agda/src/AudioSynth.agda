{-# OPTIONS --safe --without-K #-}

-- | Pure Agda (--safe --without-K) Mathematical Sonification & Acoustic Parameter Engine.
--   Maps the verified geometric, topological, arithmetic, and L-function invariants of all
--   40 spiral exhibits (#01 – #40) into structured stereo synthesis profiles (JSON) consumed
--   both by `scripts/build_audio.py` (offline 44.1 kHz WAV/MP3 batch renderer) and
--   `docs/audio-engine.js` (interactive WebAudio gallery synthesizer).

module AudioSynth where

open import Core.Prelude
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.String using (primStringToList; primStringFromList)
open import Agda.Builtin.Int using (Int)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Render.SvgEngine using
  ( Float
  ; primNatToFloat
  ; primIntToFloat
  ; primFloatRound
  ; primShowFloat
  ; _+f_
  ; _-f_
  ; _*f_
  ; _/f_
  ; negF
  ; _<f_
  ; πF
  ; τF
  ; φF
  ; primFloatSqrt
  ; primFloatExp
  ; primFloatLog
  ; primFloatPow
  ; primFloatSin
  ; primFloatCos
  ; primFloatCosh
  ; sampleIndices
  ; charIs
  )
open import Vol1Planar
open import Vol2Space
open import Vol3HigherDim
open import Vol4InfiniteDim
open import Vol5GodelCTC
open import Vol7BeyondErlangen
open import Vol8ArithmeticHorizons
open import Vol8Metamathematics
open import Vol9LanglandsSanctuary
open import Overture00Leibniz

-- ============================================================================
-- 1. Precision JSON Formatting & Escaping (Zero Postulates, --safe)
-- ============================================================================

fmtF4 : Float → String
fmtF4 x with primFloatRound (x *f 10000.0)
... | just i  = primShowFloat (primIntToFloat i /f 10000.0)
... | nothing = "0.0"

private
  jsonCharIs : Char → String → Bool
  jsonCharIs = charIs

  escapeJsonChar : Char → String
  escapeJsonChar c with jsonCharIs c "\\"
  ... | true  = "\\\\"
  ... | false with jsonCharIs c "\""
  ...   | true  = "\\\""
  ...   | false with jsonCharIs c "\n"
  ...     | true  = "\\n"
  ...     | false = primStringFromList (c ∷ [])

  escapeJsonChars : List Char → String
  escapeJsonChars []       = ""
  escapeJsonChars (c ∷ cs) = escapeJsonChar c ++s escapeJsonChars cs

jsonEscape : String → String
jsonEscape s = escapeJsonChars (primStringToList s)

jsonStr : String → String
jsonStr s = "\"" ++s jsonEscape s ++s "\""

-- ============================================================================
-- 2. Typed Mathematical Synthesis Records (Avoids Raw List Float in JS Backend)
-- ============================================================================

record AudioVoice : Set where
  constructor mkVoice
  field
    freqHz   : Float   -- Oscillator base frequency (Hz)
    amp      : Float   -- Relative partial amplitude [0..1]
    phaseRad : Float   -- Initial phase offset (radians)
    pan      : Float   -- Stereo field position [-1.0 Left .. +1.0 Right]
    modParam : Float   -- Auxiliary mathematical invariant (chirp, decay, or beat detune Hz)

record AudioProfile : Set where
  constructor mkAudioProfile
  field
    meta        : SpiralExhibitMeta
    engineMode  : String
    durationSec : Float
    baseFreqHz  : Float
    sweepRatio  : Float
    timbreParam : Float
    voices      : List AudioVoice

private
  voiceToJson : AudioVoice → String
  voiceToJson v =
    let open AudioVoice v in
    "{\"freqHz\":" ++s fmtF4 freqHz ++s
    ",\"amp\":" ++s fmtF4 amp ++s
    ",\"phaseRad\":" ++s fmtF4 phaseRad ++s
    ",\"pan\":" ++s fmtF4 pan ++s
    ",\"modParam\":" ++s fmtF4 modParam ++s "}"

  voicesToJson : List AudioVoice → String
  voicesToJson vs = "[" ++s intercalateStr "," (mapList voiceToJson vs) ++s "]"

  profileToJson : AudioProfile → String
  profileToJson prof =
    let open AudioProfile prof
        open SpiralExhibitMeta meta
    in "  {\"id\":" ++s jsonStr exhibitNo ++s
       ",\"slug\":" ++s jsonStr slug ++s
       ",\"audioFile\":" ++s jsonStr ("spiral-" ++s exhibitNo ++s ".mp3") ++s
       ",\"volume\":" ++s jsonStr volume ++s
       ",\"title\":" ++s jsonStr title ++s
       ",\"discoverers\":" ++s jsonStr (discoverers ++s " (" ++s year ++s ")") ++s
       ",\"formula\":" ++s jsonStr formulaDisplay ++s
       ",\"historicalNote\":" ++s jsonStr historicalNote ++s
       ",\"engineMode\":" ++s jsonStr engineMode ++s
       ",\"durationSec\":" ++s fmtF4 durationSec ++s
       ",\"baseFreqHz\":" ++s fmtF4 baseFreqHz ++s
       ",\"sweepRatio\":" ++s fmtF4 sweepRatio ++s
       ",\"timbreParam\":" ++s fmtF4 timbreParam ++s
       ",\"voices\":" ++s voicesToJson voices ++s "}"

-- ============================================================================
-- 3. Mathematical Harmonic Series Constructors
-- ============================================================================

private
  -- Power-law radial pitch mapping f_k = f₀ · (k + 1)^α for classical polar & Cesàro spirals
  powerLawVoices : Float → Float → Float → Nat → List AudioVoice
  powerLawVoices f₀ α panSpread count =
    mapList
      (λ k →
        let k1  = primNatToFloat (suc k)
            fr  = f₀ *f primFloatPow k1 α
            amp = 0.55 /f primFloatPow k1 0.85
            pan = panSpread *f primFloatSin (primNatToFloat k *f 1.25)
        in mkVoice fr amp (primNatToFloat k *f 0.35) pan α)
      (sampleIndices count)

  -- Geometric / logarithmic self-similar voices f_k = f₀ · ratio^k
  geometricVoices : Float → Float → Nat → List AudioVoice
  geometricVoices f₀ ratio count =
    mapList
      (λ k →
        let kf  = primNatToFloat k
            fr  = f₀ *f primFloatPow ratio kf
            amp = 0.52 /f (1.0 +f (0.45 *f kf))
            pan = 0.65 *f primFloatCos (kf *f 1.0472)
        in mkVoice fr amp (kf *f 0.5236) pan ratio)
      (sampleIndices count)

  -- Factorial weight 1 / n! for #37 Taylor 90° Orthogonal Convergence Chord
  factFloat : Nat → Float
  factFloat zero    = 1.0
  factFloat (suc k) = primNatToFloat (suc k) *f factFloat k

  -- #00 Leibniz 1712 Epigraph Overture: Exact Agda DFT harmonics (k = ±1 .. ±12) on C2=65.41 Hz overtone series
  leibnizOvertureVoices : List AudioVoice
  leibnizOvertureVoices =
    mapList
      (λ i →
        let kNat  = suc i
            kF    = primNatToFloat kNat
            mPos  = computeDFTMode kF
            mNeg  = computeDFTMode (negF kF)
            rawA  = 0.14 +f (0.018 *f (DFTMode.mag mPos +f (0.28 *f DFTMode.mag mNeg)))
            amp   = if 0.66 <f rawA then 0.66 else rawA
            freq  = 65.4064 *f (1.0 +f kF)   -- Natural harmonic overtones 2..13 of C2 (C3=130.81 Hz ..)
            ph    = DFTMode.phase mPos
            pan   = 0.74 *f primFloatSin ((kF *f 0.85) +f ph)
        in mkVoice freq amp ph pan kF)
      (sampleIndices 11)

  -- #31 Klein Sails alternating Fibonacci continued-fraction convergents p_n / q_n → φ
  kleinConvergentVoices : List AudioVoice
  kleinConvergentVoices =
      mkVoice (220.0 *f (1.0  /f 1.0))  0.42 0.0  -0.80 0.0    -- 1/1 < φ (Lower Sail, Left)
    ∷ mkVoice (220.0 *f (2.0  /f 1.0))  0.42 0.4   0.80 1.0    -- 2/1 > φ (Upper Sail, Right)
    ∷ mkVoice (220.0 *f (3.0  /f 2.0))  0.45 0.8  -0.64 2.0    -- 3/2 < φ (Lower Sail, Left)
    ∷ mkVoice (220.0 *f (5.0  /f 3.0))  0.45 1.2   0.64 3.0    -- 5/3 > φ (Upper Sail, Right)
    ∷ mkVoice (220.0 *f (8.0  /f 5.0))  0.48 1.6  -0.44 4.0    -- 8/5 < φ (Lower Sail, Left)
    ∷ mkVoice (220.0 *f (13.0 /f 8.0))  0.48 2.0   0.44 5.0    -- 13/8 > φ (Upper Sail, Right)
    ∷ mkVoice (220.0 *f (21.0 /f 13.0)) 0.52 2.4  -0.22 6.0    -- 21/13 < φ
    ∷ mkVoice (220.0 *f φF)             0.62 0.0   0.00 7.0    -- Irrational cusp φ unison!
    ∷ []

  -- #32 Lamé Fibonacci Euclidean step accents (1, 2, 3, 5, 8, 13 pulses) + L^p morphing harmonics
  lameFibonacciVoices : List AudioVoice
  lameFibonacciVoices =
      mkVoice 110.0  0.55 0.0  -0.30 1.0
    ∷ mkVoice 165.0  0.48 0.3   0.30 2.0
    ∷ mkVoice 220.0  0.52 0.6  -0.50 3.0
    ∷ mkVoice 330.0  0.42 0.9   0.50 5.0
    ∷ mkVoice 440.0  0.34 1.2  -0.25 8.0
    ∷ mkVoice 550.0  0.26 1.5   0.25 13.0
    ∷ []

  -- #33 p-adic Solenoid (p = 2) nested octave-doubling & sub-octave ghost filaments
  padicSolenoidVoices : List AudioVoice
  padicSolenoidVoices =
      mkVoice 55.0   0.46 0.00 -0.70 0.125   -- 2⁻² sub-octave Cantor tube
    ∷ mkVoice 110.0  0.54 0.78  0.65 0.25    -- 2⁻¹ half-winding solenoid thread
    ∷ mkVoice 220.0  0.60 1.57 -0.45 0.50    -- Base torus meridian S¹
    ∷ mkVoice 440.0  0.44 2.35  0.45 1.00    -- 2¹ dyadic covering harmonic
    ∷ mkVoice 880.0  0.30 3.14 -0.60 2.00    -- 2² ghost overtone
    ∷ mkVoice 1760.0 0.18 3.92  0.60 4.00    -- 2³ fine ultrametric shimmer
    ∷ []

  -- #34 Sierpiński Arrowhead & Pascal mod 2 carry-free 16-step arpeggio voices (d_H = log₂ 3 ≈ 1.58496)
  sierpinskiMod2Voices : List AudioVoice
  sierpinskiMod2Voices =
    mapList
      (λ k →
        let active = lucasMod2BitSubmask 4 k 11   -- Row 11 = 1011₂ carry-free Pascal pattern
            kf     = primNatToFloat k
            pitch  = 165.0 *f primFloatPow 1.0905 kf
            amp    = if active then 0.52 else 0.08
            pan    = if mod2Bool k then 0.62 else -0.62
        in mkVoice pitch amp (kf *f 1.0471975) pan (if active then 1.0 else 0.0))
      (sampleIndices 15)

  -- #35 Suslin Tree & ccc Horizon: incommensurable non-periodic suspended overtone cluster
  suslinAperiodicVoices : List AudioVoice
  suslinAperiodicVoices =
      mkVoice 196.0                          0.48 0.00 -0.72 1.0
    ∷ mkVoice (196.0 *f primFloatSqrt 2.0)   0.44 0.71  0.68 1.4142
    ∷ mkVoice (196.0 *f φF)                  0.42 1.37 -0.52 1.6180
    ∷ mkVoice (196.0 *f primFloatSqrt 3.0)   0.40 2.09  0.48 1.7321
    ∷ mkVoice (196.0 *f (πF /f 1.5))         0.34 2.83 -0.32 2.0944
    ∷ mkVoice (196.0 *f primFloatSqrt 5.0)   0.30 3.59  0.30 2.2361
    ∷ []

  -- #36 Gödel–Cantor–Lawvere Shepard–Risset Endless Self-Referential Strange Loop (6 octaves)
  shepardStrangeLoopVoices : List AudioVoice
  shepardStrangeLoopVoices =
      mkVoice 55.0   0.50 0.00 -0.55 0.0
    ∷ mkVoice 110.0  0.58 1.05  0.55 1.0
    ∷ mkVoice 220.0  0.64 2.09 -0.38 2.0
    ∷ mkVoice 440.0  0.58 3.14  0.38 3.0
    ∷ mkVoice 880.0  0.42 4.19 -0.20 4.0
    ∷ mkVoice 1760.0 0.24 5.24  0.20 5.0
    ∷ []

  -- #37 Taylor 90° Orthogonal Convergence Chord (factorial weights 1/n!, +90° = π/2 phase steps)
  taylorOrthogonalVoices : List AudioVoice
  taylorOrthogonalVoices =
    mapList
      (λ n →
        let nf   = primNatToFloat n
            freq = 165.0 *f (1.0 +f (0.5 *f nf))
            amp  = 0.72 /f primFloatSqrt (factFloat n)
            ph   = nf *f (0.5 *f πF)             -- Exact +90° orthogonal phase rotation!
            pan  = 0.68 *f primFloatCos ph
        in mkVoice freq amp ph pan nf)
      (sampleIndices 7)

  -- #38 Dirichlet Series L-Engine: frequencies ∝ (1 + 0.62 ln n), Left = χ₄(n), Right = μ(n)
  dirichletLogVoices : List AudioVoice
  dirichletLogVoices =
      mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 1.0)))  0.58  0.00  0.00  1.0
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 2.0)))  0.44  3.14  0.72 -1.0   -- μ(2) = -1 (Right)
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 3.0)))  0.52  3.14 -0.72 -1.0   -- χ₄(3)=-1, μ(3)=-1
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 5.0)))  0.46  0.00 -0.64  1.0   -- χ₄(5)=+1, μ(5)=-1
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 6.0)))  0.38  0.00  0.64  1.0   -- μ(6) = +1 (Right)
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 7.0)))  0.42  3.14 -0.52 -1.0   -- χ₄(7)=-1, μ(7)=-1
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 9.0)))  0.34  0.00 -0.45  1.0   -- χ₄(9)=+1
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 10.0))) 0.32  0.00  0.55  1.0   -- μ(10)=+1
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 11.0))) 0.33  3.14 -0.38 -1.0   -- χ₄(11)=-1, μ(11)=-1
    ∷ mkVoice (165.0 *f (1.0 +f (0.62 *f primFloatLog 13.0))) 0.31  0.00  0.35  1.0   -- χ₄(13)=+1, μ(13)=-1
    ∷ []

  -- #39 Birch & Swinnerton-Dyer: s = 1 Storm-Eye 55/110 Hz resonance + verified y² = x³ - x traces a_p
  bsdStormEyeVoices : List AudioVoice
  bsdStormEyeVoices =
      mkVoice 55.0   0.64 0.00  0.00  0.0    -- Deep s = 1 Storm-Eye sub-bass pedal (A1)
    ∷ mkVoice 110.0  0.56 0.00  0.00  1.0    -- Central L(E, 1) ≠ 0 fundamental anchor (A2)
    ∷ mkVoice (110.0 *f (1.0 +f primFloatLog 5.0))  0.40 3.14 -0.68 -2.0   -- p = 5:  a_5  = -2
    ∷ mkVoice (110.0 *f (1.0 +f primFloatLog 9.0))  0.34 3.14  0.52 -3.0   -- n = 9:  a_9  = -3
    ∷ mkVoice (110.0 *f (1.0 +f primFloatLog 13.0)) 0.52 0.00  0.72  6.0   -- p = 13: a_13 = +6
    ∷ mkVoice (110.0 *f (1.0 +f primFloatLog 17.0)) 0.36 0.00 -0.54  2.0   -- p = 17: a_17 = +2
    ∷ mkVoice (110.0 *f (1.0 +f primFloatLog 29.0)) 0.38 3.14  0.42 -10.0  -- p = 29: a_29 = -10
    ∷ []

  -- #40 Langlands Grand Unification: Left Galois Gold & Right Automorphic Cyan Beat-Locking 4:5:6:8 Major Triad!
  -- modParam stores initial detune Δf (Hz); as (1 - t/T)³ → 0, Left & Right lock into pure 4:5:6:8 unison!
  langlandsUnificationVoices : List AudioVoice
  langlandsUnificationVoices =
      -- Left Channel: Galois Gold (Arithmetic Frobenius side ρ_E)
      mkVoice 220.0 0.56 0.00 -0.88  3.60    -- Root A3 (4)  +3.60 Hz initial arithmetic detune
    ∷ mkVoice 275.0 0.48 0.40 -0.82  4.50    -- Maj 3rd C#4 (5) +4.50 Hz
    ∷ mkVoice 330.0 0.52 0.80 -0.76  5.40    -- Fifth E4 (6) +5.40 Hz
    ∷ mkVoice 440.0 0.38 1.20 -0.70  7.20    -- Octave A4 (8) +7.20 Hz
      -- Right Channel: Automorphic Cyan (Modular Hecke eigenform side π_f)
    ∷ mkVoice 220.0 0.56 1.57  0.88 -3.60    -- Root A3 (4)  -3.60 Hz initial modular detune
    ∷ mkVoice 275.0 0.48 1.17  0.82 -4.50    -- Maj 3rd C#4 (5) -4.50 Hz
    ∷ mkVoice 330.0 0.52 0.77  0.76 -5.40    -- Fifth E4 (6) -5.40 Hz
    ∷ mkVoice 440.0 0.38 0.37  0.70 -7.20    -- Octave A4 (8) -7.20 Hz
    ∷ []

-- ============================================================================
-- 4. Master Acoustic Catalog for All 40 Exhibits (#01 – #40)
-- ============================================================================

all40AudioProfiles : List AudioProfile
all40AudioProfiles =
    -- Overture #00: Leibniz's 1712 Epigraph Fourier Spiral & Overtone Chord
    mkAudioProfile meta00-LeibnizOverture "leibniz_fourier" 6.0 130.81 1.618 91.0 leibnizOvertureVoices

    -- Volume I: Planar & Complex Spirals (#01 – #11)
  ∷ mkAudioProfile meta01-Archimedean "polar_sweep" 6.0 196.0 2.00 1.00 (powerLawVoices 196.0 1.00 0.55 5)
  ∷ mkAudioProfile meta02-Fermat      "polar_sweep" 6.0 220.0 1.73 0.50 (powerLawVoices 220.0 0.50 0.85 5)
  ∷ mkAudioProfile meta03-Hyperbolic  "polar_sweep" 6.0 440.0 0.45 -1.0 (powerLawVoices 440.0 -0.65 0.60 5)
  ∷ mkAudioProfile meta04-Lituus      "polar_sweep" 6.0 392.0 0.55 -0.5 (powerLawVoices 392.0 -0.50 0.65 5)
  ∷ mkAudioProfile meta05-Logarithmic "log_selfsim" 6.0 196.0 2.62 0.22 (geometricVoices 196.0 1.246 5)
  ∷ mkAudioProfile meta06-Golden      "log_selfsim" 6.0 196.0 φF   1.618 (geometricVoices 196.0 1.272 5)
  ∷ mkAudioProfile meta07-Clothoid    "fresnel_fm"  6.0 220.0 2.40 2.00 (powerLawVoices 220.0 0.75 0.80 5)
  ∷ mkAudioProfile meta08-Cotes       "polar_sweep" 6.0 220.0 1.85 0.35
      ( mkVoice 220.0 0.55 0.0 -0.65 1.0
      ∷ mkVoice (220.0 *f primFloatCosh 0.38) 0.46 0.7 0.0 2.0
      ∷ mkVoice (220.0 *f primFloatExp 0.35)  0.42 1.4 0.65 3.0 ∷ [] )
  ∷ mkAudioProfile meta09-Theodorus   "discrete_steps" 6.0 196.0 2.83 0.50 (powerLawVoices 196.0 0.50 0.70 7)
  ∷ mkAudioProfile meta10-Ulam        "discrete_steps" 6.0 165.0 2.50 2.00
      ( mkVoice 165.0 0.50 0.0 -0.7 2.0 ∷ mkVoice 247.5 0.46 0.5 0.6 3.0
      ∷ mkVoice 275.0 0.44 1.0 -0.5 5.0 ∷ mkVoice 385.0 0.40 1.5 0.5 7.0
      ∷ mkVoice 495.0 0.34 2.0 -0.3 11.0 ∷ mkVoice 577.5 0.30 2.5 0.3 13.0 ∷ [] )
  ∷ mkAudioProfile meta11-Smith       "damped_mobius" 6.0 246.94 0.62 0.45 (geometricVoices 246.94 1.18 5)

    -- Volume II: 3D Space Spirals & Helices (#12 – #18)
  ∷ mkAudioProfile meta12-Helix       "rotary_3d" 6.0 220.0 1.50 1.00 (geometricVoices 220.0 1.50 4)
  ∷ mkAudioProfile meta13-Lancret     "rotary_3d" 6.0 220.0 1.50 1.33 (geometricVoices 220.0 1.3333 4)
  ∷ mkAudioProfile meta14-Loxodrome   "rotary_3d" 6.0 196.0 2.25 0.85 (geometricVoices 196.0 1.26 5)
  ∷ mkAudioProfile meta15-Conical     "polar_sweep" 6.0 185.0 2.40 1.10 (powerLawVoices 185.0 0.82 0.72 5)
  ∷ mkAudioProfile meta16-TorusKnot   "torus_fm"  6.0 220.0 1.6667 1.60
      ( mkVoice 220.0 0.56 0.0 -0.75 3.0 ∷ mkVoice 366.67 0.50 1.57 0.75 5.0
      ∷ mkVoice 440.0 0.36 0.78 -0.40 6.0 ∷ mkVoice 550.0 0.30 2.35 0.40 8.0 ∷ [] )
  ∷ mkAudioProfile meta17-DNA         "dna_duplex" 6.0 220.0 1.50 2.40
      ( mkVoice 220.0 0.56 0.00 -0.80 1.0 ∷ mkVoice 220.0 0.56 2.40 0.80 2.0
      ∷ mkVoice 330.0 0.42 0.00 -0.55 3.0 ∷ mkVoice 330.0 0.42 2.40 0.55 4.0
      ∷ mkVoice 440.0 0.28 1.20  0.00 10.5 ∷ [] )
  ∷ mkAudioProfile meta18-Superhelix  "torus_fm"  6.0 196.0 1.75 7.00 (geometricVoices 196.0 1.32 5)

    -- Volume III – V: Higher-Dim, Hilbert Space & Gödel Spacetime (#19 – #24)
  ∷ mkAudioProfile meta19-LieMulti    "quasi_chord" 6.0 220.0 1.618 3.00
      ( mkVoice 220.0 0.52 0.0 -0.75 1.0 ∷ mkVoice (220.0 *f primFloatSqrt 2.0) 0.48 0.9 0.0 1.4142
      ∷ mkVoice (220.0 *f φF) 0.45 1.8 0.75 1.6180 ∷ mkVoice (220.0 *f primFloatSqrt 3.0) 0.35 2.7 -0.35 1.7321 ∷ [] )
  ∷ mkAudioProfile meta20-Hopf        "rotary_3d"  6.0 220.0 1.50 2.00
      ( mkVoice 220.0 0.55 0.0 -0.82 1.0 ∷ mkVoice 330.0 0.52 1.57 0.82 1.5
      ∷ mkVoice 440.0 0.38 3.14 -0.45 2.0 ∷ mkVoice 495.0 0.32 4.71 0.45 2.25 ∷ [] )
  ∷ mkAudioProfile meta21-Schoenberg  "quasi_chord" 6.0 165.0 1.25 0.50 (powerLawVoices 165.0 0.65 0.60 5)
  ∷ mkAudioProfile meta22-Brownian    "fresnel_fm"  6.0 174.61 1.80 0.50 (powerLawVoices 174.61 0.58 0.82 6)
  ∷ mkAudioProfile meta23-Quantum     "quasi_chord" 6.0 146.83 2.00 1.00
      ( mkVoice 146.83 0.56 0.0 -0.70 1.0 ∷ mkVoice 220.25 0.48 0.8 0.70 2.0
      ∷ mkVoice 293.66 0.42 1.6 -0.45 3.0 ∷ mkVoice 440.50 0.34 2.4 0.45 4.0 ∷ [] )
  ∷ mkAudioProfile meta24-GodelCTC    "ctc_inversion" 6.0 130.81 0.50 1.414 (geometricVoices 130.81 1.35 5)

    -- Volume VII: Beyond Erlangen (#25 – #30)
  ∷ mkAudioProfile meta25-RiemannZeta "zeta_zeros" 6.0 197.89 1.50 0.50
      ( mkVoice (14.1347 *f 14.0) 0.56 0.00 -0.75 14.1347
      ∷ mkVoice (21.0220 *f 14.0) 0.48 1.57  0.75 21.0220
      ∷ mkVoice (25.0109 *f 14.0) 0.44 3.14 -0.48 25.0109
      ∷ mkVoice (30.4249 *f 14.0) 0.38 4.71  0.48 30.4249 ∷ [] )
  ∷ mkAudioProfile meta26-Curlicue    "fresnel_fm" 6.0 220.0 φF 3.1416 (geometricVoices 220.0 1.236 6)
  ∷ mkAudioProfile meta27-Sacks       "discrete_steps" 6.0 196.0 2.24 0.50 (powerLawVoices 196.0 0.50 0.76 6)
  ∷ mkAudioProfile meta28-LimitCycle  "limit_cycle" 6.0 261.63 1.00 1.00
      ( mkVoice 261.63 0.58 0.0 -0.60 0.25 ∷ mkVoice 329.63 0.46 1.2 0.60 1.85
      ∷ mkVoice 392.00 0.42 2.4  0.00 1.00 ∷ [] )
  ∷ mkAudioProfile meta29-Kerr        "polar_sweep" 6.0 110.0 3.00 0.96 (geometricVoices 110.0 1.414 5)
  ∷ mkAudioProfile meta30-Beltrami    "rotary_3d"   6.0 220.0 1.50 1.00
      ( mkVoice 220.00 0.55 0.00 -0.80 1.0
      ∷ mkVoice 277.18 0.50 2.09  0.00 1.0
      ∷ mkVoice 329.63 0.52 4.19  0.80 1.0 ∷ [] )

    -- Volume VIII: Arithmetic, Non-Archimedean & Metamathematical Horizons (#31 – #36)
  ∷ mkAudioProfile meta31-KleinSails        "cf_alternating"   6.0 220.0 φF    1.618 kleinConvergentVoices
  ∷ mkAudioProfile meta32-LameSuperellipse  "fibonacci_pulse"  6.0 110.0 2.00  4.000 lameFibonacciVoices
  ∷ mkAudioProfile meta33-PadicSolenoid     "padic_octaves"    6.0 220.0 2.00  2.000 padicSolenoidVoices
  ∷ mkAudioProfile meta34-SierpinskiArrowhead "mod2_arpeggio"  6.0 165.0 1.585 2.000 sierpinskiMod2Voices
  ∷ mkAudioProfile meta35-SuslinTree        "suslin_aperiodic" 6.0 196.0 1.414 0.000 suslinAperiodicVoices
  ∷ mkAudioProfile meta36-GodelLawvere      "shepard_loop"     6.0 220.0 2.00  6.000 shepardStrangeLoopVoices

    -- Volume IX: The Langlands Sanctuary (#37 – #40)
  ∷ mkAudioProfile meta37-TaylorSpiral         "taylor_orthogonal"   6.0 165.0 1.50 1.5708 taylorOrthogonalVoices
  ∷ mkAudioProfile meta38-DirichletEngine      "dirichlet_log_chord" 6.0 165.0 1.62 4.0000 dirichletLogVoices
  ∷ mkAudioProfile meta39-BSDElliptic          "bsd_storm_eye"       6.0 110.0 1.00 1.0000 bsdStormEyeVoices
  ∷ mkAudioProfile meta40-LanglandsUnification "langlands_phaselock" 6.0 220.0 1.25 3.6000 langlandsUnificationVoices
  ∷ []

allAudioProfilesJson : String
allAudioProfilesJson =
  "{\n  \"generator\": \"Agda 2.8 (--safe --without-K) · AudioSynth.agda\",\n" ++s
  "  \"sampleRateHz\": 44100,\n" ++s
  "  \"defaultDurationSec\": 6.0,\n" ++s
  "  \"exhibits\": [\n" ++s
  intercalateStr ",\n" (mapList profileToJson all40AudioProfiles) ++s
  "\n  ]\n}\n"
