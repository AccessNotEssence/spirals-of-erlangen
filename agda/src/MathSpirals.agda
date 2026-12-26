{-# OPTIONS --safe --without-K #-}

-- | Master Verification & Asset-Generation Root Module for Agda 2.8.
--   Every module in this project—including the dynamic SVG museum renderer—is verified
--   under `--safe --without-K` with zero postulates.

module MathSpirals where

open import Core.Prelude public
open import Vol1Planar public
open import Vol2Space public
open import Vol3HigherDim public
open import Vol4InfiniteDim public
open import Vol5GodelCTC public
open import Vol7BeyondErlangen public
open import Vol8ArithmeticHorizons public
open import Vol8Metamathematics public
open import Vol9LanglandsSanctuary public
open import Vol6Unification public
open import Render.SvgEngine public
open import Overture00Leibniz public
open import Render.GenerateAll public
open import AudioSynth public
