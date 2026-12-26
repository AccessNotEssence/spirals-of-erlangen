#!/usr/bin/env python3
"""
Spirals of Erlangen — Pure-Audio Mathematical Sonification & Batch Packager (#01 – #40)
========================================================================================
Reads the formal acoustic parameter catalog emitted by Agda 2.8 (`--safe --without-K`)
at `docs/audio-profiles.json` (from `agda/src/AudioSynth.agda`), synthesizes 6.0-second
44.1 kHz 16-bit stereo PCM mathematical soundscapes, and encodes lightweight 128 kbps
`.mp3` files into `docs/media/spiral-XX.mp3` via local `ffmpeg`.

Usage:
  python scripts/build_audio.py --ids 39,40
  python scripts/build_audio.py --all
"""

from __future__ import annotations

import argparse
import json
import math
import shutil
import subprocess
import sys
import tempfile
import wave
from pathlib import Path
from typing import Dict, List

import numpy as np


REPO_ROOT = Path(__file__).resolve().parent.parent
PROFILES_JSON = REPO_ROOT / "docs" / "audio-profiles.json"
EMIT_JS = REPO_ROOT / "agda" / "emit-audio-json.js"
MEDIA_DIR = REPO_ROOT / "docs" / "media"


def resolve_ffmpeg() -> str:
    """Locate system ffmpeg or fall back to imageio-ffmpeg's bundled static binary."""
    exe = shutil.which("ffmpeg")
    if exe:
        return exe
    try:
        import imageio_ffmpeg  # type: ignore

        return imageio_ffmpeg.get_ffmpeg_exe()
    except Exception as exc:
        raise RuntimeError(
            "Could not find `ffmpeg` on PATH or via `imageio-ffmpeg`. "
            "Install ffmpeg or run `pip install imageio-ffmpeg`."
        ) from exc


def load_profiles() -> dict:
    """Load `docs/audio-profiles.json`, auto-emitting via Node if needed."""
    if not PROFILES_JSON.exists():
        if not EMIT_JS.exists():
            raise FileNotFoundError(f"Missing {PROFILES_JSON} and {EMIT_JS}")
        subprocess.run(["node", str(EMIT_JS)], cwd=str(REPO_ROOT), check=True)
    with PROFILES_JSON.open("r", encoding="utf-8") as fh:
        return json.load(fh)


def parse_id_selection(ids_arg: str | None, build_all: bool, available: List[str]) -> List[str]:
    if build_all:
        return list(available)
    if not ids_arg:
        raise ValueError("Specify either `--ids 39,40` or `--all`.")
    selected: List[str] = []
    avail_set = set(available)
    for token in ids_arg.split(","):
        tok = token.strip()
        if not tok:
            continue
        if "-" in tok:
            lo_s, hi_s = tok.split("-", 1)
            for num in range(int(lo_s), int(hi_s) + 1):
                cid = f"{num:02d}"
                if cid not in avail_set:
                    raise ValueError(f"Unknown exhibit ID: {cid}")
                if cid not in selected:
                    selected.append(cid)
        else:
            cid = f"{int(tok):02d}"
            if cid not in avail_set:
                raise ValueError(f"Unknown exhibit ID: {cid}")
            if cid not in selected:
                selected.append(cid)
    return selected


def equal_power_pan(pan: np.ndarray | float) -> tuple[np.ndarray | float, np.ndarray | float]:
    """Convert stereo pan in [-1, +1] to equal-power (gain_L, gain_R)."""
    angle = (np.clip(pan, -1.0, 1.0) + 1.0) * (math.pi / 4.0)
    return np.cos(angle), np.sin(angle)


def add_stereo_hall(left: np.ndarray, right: np.ndarray, sr: int) -> tuple[np.ndarray, np.ndarray]:
    """Subtle multi-tap Schroeder/Haas stereo gallery ambience without muddying phase."""
    taps = [
        (int(0.023 * sr), 0.14, True),
        (int(0.041 * sr), 0.11, False),
        (int(0.067 * sr), 0.08, True),
        (int(0.103 * sr), 0.05, False),
    ]
    out_l = left.copy()
    out_r = right.copy()
    for delay, gain, cross in taps:
        if delay >= len(left):
            continue
        if cross:
            out_l[delay:] += gain * right[:-delay]
            out_r[delay:] += gain * left[:-delay]
        else:
            out_l[delay:] += gain * left[:-delay]
            out_r[delay:] += gain * right[:-delay]
    return out_l, out_r


def synthesize_exhibit(profile: Dict, sr: int = 44100) -> np.ndarray:
    """
    Synthesize a 2-channel stereo float64 waveform of shape (N, 2) in [-1, 1]
    strictly parameterized by Agda's verified mathematical invariants.
    """
    dur = float(profile.get("durationSec", 6.0))
    n_samples = int(round(dur * sr))
    t = np.arange(n_samples, dtype=np.float64) / float(sr)
    u = t / dur  # Normalized time [0, 1)

    mode = profile["engineMode"]
    base_f = float(profile["baseFreqHz"])
    sweep = float(profile["sweepRatio"])
    timbre = float(profile["timbreParam"])
    voices = profile["voices"]

    left = np.zeros(n_samples, dtype=np.float64)
    right = np.zeros(n_samples, dtype=np.float64)
    two_pi = 2.0 * math.pi

    if mode == "leibniz_fourier":
        # #00 Leibniz 1712 Epigraph Overture:
        # "Music is a hidden arithmetic exercise of the soul, which does not know that it is counting."
        # Combines Agda's exact 12 complex DFT harmonic voices (weighted by |X_k| and arg(X_k))
        # with a delicate 91-character hidden-counting C-Lydian celestial harp pausing on every space!
        epigraph = "Music is a hidden arithmetic exercise of the soul, which does not know that it is counting."
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            k_num = float(v["modParam"])

            onset = 0.032 * idx
            gate = 0.5 * (1.0 + np.tanh((u - onset) / 0.04))
            shimmer = 0.78 + 0.22 * np.cos(two_pi * (0.25 * k_num) * u + ph0)
            sig = amp * gate * shimmer * (
                np.sin(two_pi * f0 * t + ph0) + 0.14 * np.sin(two_pi * 2.0 * f0 * t + ph0)
            )
            pan_t = pan0 * np.cos(two_pi * 0.5 * u + 0.3 * idx)
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

        # Warm C2 (65.41 Hz) + G2 (98.00 Hz) deep-space pedal
        pedal = 0.30 * np.sin(two_pi * 65.4064 * t) + 0.18 * np.sin(two_pi * 98.1096 * t)
        left += pedal
        right += pedal

        # 91-character hidden arithmetic counting harp (pausing on the 16 word-dividing spaces)
        lydian_notes = [261.63, 293.66, 329.63, 369.99, 392.00, 440.00, 493.88, 523.25, 587.33, 659.25]
        n_chars = len(epigraph)
        span_start, span_dur = 0.18, dur - 0.58
        for j, ch in enumerate(epigraph):
            code = ord(ch)
            if code <= 46:
                continue  # Word spaces, comma, and period act as musical rests
            t0 = span_start + (j / float(n_chars)) * span_dur
            dt = t - t0
            mask = (dt >= 0.0) & (dt < 0.32)
            if not np.any(mask):
                continue
            note_f = lydian_notes[(code - 65) % len(lydian_notes)]
            env = (1.0 - np.exp(-dt[mask] / 0.004)) * np.exp(-dt[mask] / 0.075)
            pluck = 0.15 * env * np.sin(two_pi * note_f * t[mask])
            theta_j = (0.5 * math.pi) - (two_pi * j / float(n_chars))
            gl, gr = equal_power_pan(0.75 * math.cos(theta_j))
            left[mask] += gl * pluck
            right[mask] += gr * pluck

    elif mode == "langlands_phaselock":
        # #40 Langlands Grand Unification:
        # Left = Galois Gold (+Δf), Right = Automorphic Cyan (-Δf), 4:5:6:8 Just Major Triad.
        # During u in [0, 0.68], arithmetic & automorphic frequencies attract cubically and
        # initial phase offsets smoothly align to 0, locking into radiant unified consonance!
        u_lock = np.clip(u / 0.68, 0.0, 1.0)
        rem = (1.0 - u_lock) ** 3
        # Analytical integral of (1 - s)^3 over s in [0, u/0.68] for continuous phase!
        rem_int = 0.68 * dur * (1.0 - (1.0 - u_lock) ** 4) / 4.0

        for v in voices:
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            df0 = float(v["modParam"])  # +Δf for Galois Gold, -Δf for Automorphic Cyan

            # Smoothly converge phase offset ph0 -> 0 and stereo spread -> warm wide unison
            ph_align = ph0 * ((1.0 - u_lock) ** 2)
            inst_phase = two_pi * (f0 * t + df0 * rem_int) + ph_align
            # Add gentle 2nd harmonic warmth that blooms upon phase-lock
            lock_glow = 0.22 * (u_lock ** 2)
            sig = amp * (np.sin(inst_phase) + lock_glow * np.sin(2.0 * inst_phase))

            # Panning starts polarized (-0.88 Left Galois / +0.88 Right Automorphic) and embraces toward center
            pan_t = pan0 * (1.0 - 0.62 * (u_lock ** 2))
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

        # Sub-octave A2 (110 Hz) sanctuary pedal blooming at phase-lock
        pedal = 0.28 * (u_lock ** 1.5) * np.sin(two_pi * 110.0 * t)
        left += pedal
        right += pedal

    elif mode == "bsd_storm_eye":
        # #39 Birch & Swinnerton-Dyer Conjecture:
        # Deep 55/110 Hz s = 1 Storm-Eye resonance + congruent curve y^2 = x^3 - x Frobenius traces a_p.
        # Swirling outer storm calms into pure phase-coherent eye at u = 0.50 (t = 3.0s, s = 1).
        dist_from_eye = np.abs(u - 0.50) * 2.0  # 1 at edges -> 0 at s = 1 eye -> 1 at end
        eye_bell = np.exp(-((u - 0.50) / 0.18) ** 2)

        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            ap = float(v["modParam"])

            if idx < 2:
                # 55 Hz & 110 Hz central point s = 1 resonance (swells inside the Eye of the Storm!)
                env = 0.65 + 0.55 * eye_bell
                sig = amp * env * (
                    np.sin(two_pi * f0 * t) + 0.25 * eye_bell * np.sin(two_pi * 1.5 * f0 * t)
                )
                left += 0.72 * sig
                right += 0.72 * sig
            else:
                # Swirling L(E, 1 + it) Frobenius trace partials
                swirl_hz = 0.18 * ap * (u - 0.50)
                phase = two_pi * (f0 * t + 0.5 * swirl_hz * t) + ph0 * dist_from_eye
                env = 0.35 + 0.65 * (dist_from_eye ** 0.85)
                pan_t = pan0 * np.cos(two_pi * (0.5 + 0.08 * abs(ap)) * u)
                sig = amp * env * np.sin(phase)
                gl, gr = equal_power_pan(pan_t)
                left += gl * sig
                right += gr * sig

    elif mode == "dirichlet_log_chord":
        # #38 Dirichlet Series L-Engine:
        # Frequencies tuned to (1 + 0.62 ln n), weaving χ_4(n) Left and Möbius μ(n) Right.
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            coeff = float(v["modParam"])

            # Logarithmic phase rotation e^{-i t ln n}
            ln_rate = 0.35 * (idx + 1)
            env = 0.68 + 0.32 * np.sin(two_pi * (0.25 * (idx + 1)) * u + ph0)
            phase = two_pi * f0 * t + coeff * np.sin(two_pi * 0.5 * u * ln_rate) + ph0
            sig = amp * env * (np.sin(phase) + 0.16 * np.sin(2.0 * phase))
            pan_t = np.clip(pan0 + 0.22 * np.sin(two_pi * u * (0.4 + 0.1 * idx)), -1.0, 1.0)
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

    elif mode == "taylor_orthogonal":
        # #37 Taylor Expansion:
        # Sequential entry of n = 0..7 +90° (π/2) orthogonal factorial partials converging into chord.
        n_v = max(len(voices), 1)
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])  # n * π/2 exact orthogonal rotation
            pan0 = float(v["pan"])

            onset = 0.07 * idx
            gate = 0.5 * (1.0 + np.tanh((u - onset) / 0.035))
            # Delicate 90-degree robotic-arm articulation attack transient
            pluck = 0.45 * np.exp(-np.maximum(0.0, u - onset) / 0.08) * gate
            phase = two_pi * f0 * t + ph0
            sig = amp * (gate + pluck) * (np.sin(phase) + 0.18 * np.cos(2.0 * phase))
            gl, gr = equal_power_pan(pan0)
            left += gl * sig
            right += gr * sig

    elif mode == "shepard_loop":
        # #36 Gödel–Cantor–Lawvere Strange Loop:
        # Exact Shepard-Risset 6-octave endless upward spiral closing seamlessly at t = T -> t = 0!
        n_oct = len(voices)
        f_min = 55.0
        center_oct = 2.5
        sigma_oct = 1.25
        for k in range(n_oct):
            # Continuous octave index x(t) = k + u glides from k to k + 1 over [0, T]
            x_t = float(k) + u
            # Analytical integral of f_min * 2^(k + t/T) dt = f_min * 2^k * T / ln(2) * (2^(t/T) - 1)
            inst_phase = two_pi * f_min * (2.0 ** k) * (dur / math.log(2.0)) * ((2.0 ** u) - 1.0)
            bell = np.exp(-0.5 * ((x_t - center_oct) / sigma_oct) ** 2)
            sig = 0.55 * bell * np.sin(inst_phase)
            # Möbius one-twist stereo loop returning cleanly at u = 1
            pan_t = 0.65 * np.sin(two_pi * (u + k / float(n_oct)))
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

    elif mode == "suslin_aperiodic":
        # #35 Suslin Tree & ccc Horizon:
        # Incommensurable non-periodic suspended overtone cluster + countable antichain bell chimes.
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            irr = float(v["modParam"])

            breath = 0.65 + 0.35 * np.sin(two_pi * (0.19 * irr) * u + ph0)
            phase = two_pi * f0 * t + 0.35 * np.sin(two_pi * irr * u) + ph0
            sig = amp * breath * np.sin(phase)
            # Add delicate ccc antichain ring-slice chime
            chime_u = (0.14 + 0.135 * idx) % 0.92
            chime_env = np.exp(-np.maximum(0.0, u - chime_u) / 0.09) * (u >= chime_u)
            chime = 0.22 * amp * chime_env * np.sin(two_pi * (2.0 * f0) * t)
            pan_t = pan0 * np.cos(two_pi * 0.23 * irr * u)
            gl, gr = equal_power_pan(pan_t)
            left += gl * (sig + chime)
            right += gr * (sig + chime)

    elif mode == "mod2_arpeggio":
        # #34 Sierpiński Arrowhead & Pascal's Triangle mod 2:
        # 16-step carry-free binary Pascal arpeggio + log_2(3) fractal resonance pad.
        n_steps = len(voices)
        step_dur = dur / float(max(n_steps, 1))
        for k, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            pan0 = float(v["pan"])
            active = float(v["modParam"]) > 0.5

            t0 = k * step_dur
            dt = t - t0
            mask = dt >= 0.0
            tau = 0.38 if active else 0.12
            env = np.zeros_like(t)
            env[mask] = (1.0 - np.exp(-dt[mask] / 0.008)) * np.exp(-dt[mask] / tau)
            # Second faster fractal echo at double speed (L-system self-similarity)
            t1 = (t0 * 0.5) + (0.5 * dur)
            dt2 = t - t1
            mask2 = dt2 >= 0.0
            env2 = np.zeros_like(t)
            env2[mask2] = 0.55 * (1.0 - np.exp(-dt2[mask2] / 0.006)) * np.exp(-dt2[mask2] / (0.65 * tau))

            sig = amp * (env + env2) * (
                np.sin(two_pi * f0 * t) + (0.28 if active else 0.05) * np.sin(two_pi * 1.58496 * f0 * t)
            )
            gl, gr = equal_power_pan(pan0)
            left += gl * sig
            right += gr * sig

        # Warm sub-pad rooted at 165 Hz
        pad = 0.22 * np.sin(two_pi * 165.0 * t) + 0.14 * np.sin(two_pi * (165.0 * 1.5) * t)
        left += pad
        right += pad

    elif mode == "padic_octaves":
        # #33 p-adic Solenoid (p = 2):
        # Nested 2^k octave-doubling & sub-octave ghost filaments modulated by dyadic Cantor envelopes.
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            scale = float(v["modParam"])

            cantor_mod = 0.58 + 0.42 * np.cos(two_pi * (0.5 + scale) * u + ph0)
            # Subtle irrational solenoid winding drift (compact connected, not path-connected!)
            drift = 0.45 * np.sin(two_pi * (0.37 * (idx + 1)) * u)
            sig = amp * cantor_mod * np.sin(two_pi * f0 * t + drift + ph0)
            pan_t = pan0 * np.sin(two_pi * (0.35 + 0.25 * idx) * u + ph0)
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

    elif mode == "fibonacci_pulse":
        # #32 Lamé's Theorem & L^p Superellipse:
        # Fibonacci Euclidean division rhythmic accents (1, 2, 3, 5, 8, 13 pulses) + L^p waveshaping morph.
        # Exponent p(t) morphs smoothly from 0.6 (astroid star) -> 2.0 (circle) -> 8.0 (superellipse square)
        p_t = 0.6 * ((8.0 / 0.6) ** u)
        shape_exp = np.clip(2.0 / p_t, 0.25, 3.2)

        for v in voices:
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            fib_n = float(v["modParam"])  # 1, 2, 3, 5, 8, 13 pulses per cycle

            pulse_phase = (fib_n * u) % 1.0
            pulse_env = 0.35 + 0.65 * np.exp(-pulse_phase / 0.22)
            raw_sin = np.sin(two_pi * f0 * t + ph0)
            shaped = np.sign(raw_sin) * (np.abs(raw_sin) ** shape_exp)
            sig = amp * pulse_env * shaped
            gl, gr = equal_power_pan(pan0 * np.cos(two_pi * u))
            left += gl * sig
            right += gr * sig

    elif mode == "cf_alternating":
        # #31 Klein Sails & Caroline Series:
        # Alternating Lower Sail (Left, p_n/q_n < φ) & Upper Sail (Right, p_n/q_n > φ) dyads -> φ unison!
        n_conv = len(voices)
        seg = dur / float(n_conv)
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            pan0 = float(v["pan"])

            center_t = (idx + 0.5) * seg
            # Overlapping bell windows; the final φ convergent sustains into golden resonance
            width = seg * (1.35 if idx == n_conv - 1 else 0.85)
            win = np.exp(-0.5 * ((t - center_t) / width) ** 2)
            if idx == n_conv - 1:
                win = np.maximum(win, 0.5 * (1.0 + np.tanh((t - center_t) / 0.25)))
            # Pair with base 220 Hz tonic to make the rational interval p_n : q_n explicitly audible!
            sig = amp * win * (
                0.72 * np.sin(two_pi * f0 * t) + 0.38 * np.sin(two_pi * base_f * t)
            )
            gl, gr = equal_power_pan(pan0)
            left += gl * sig
            right += gr * sig

    elif mode == "zeta_zeros":
        # #25 Riemann Zeta Critical Line: γ_1..γ_4 spectral interference pulsing through zero crossings
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            gamma = float(v["modParam"])

            zero_pulse = np.abs(np.sin(two_pi * (0.12 * gamma) * u - 0.4 * idx))
            sig = amp * (0.35 + 0.65 * zero_pulse) * np.sin(two_pi * f0 * t + ph0)
            gl, gr = equal_power_pan(pan0 * np.cos(two_pi * u * (0.5 + 0.2 * idx)))
            left += gl * sig
            right += gr * sig

    elif mode == "limit_cycle":
        # #28 Poincaré-Bendixson Stuart-Landau Limit Cycle: inner & outer trajectories converging to r = 1
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            pan0 = float(v["pan"])
            r0 = float(v["modParam"])  # 0.25 (inner), 1.85 (outer), 1.0 (limit cycle)

            r_t = 1.0 + (r0 - 1.0) * np.exp(-3.2 * u)
            fm = 0.8 * (r_t - 1.0) * np.sin(two_pi * 4.0 * u)
            sig = amp * np.clip(r_t, 0.2, 1.5) * np.sin(two_pi * f0 * t + fm)
            gl, gr = equal_power_pan(pan0 * np.cos(two_pi * 1.5 * u + idx))
            left += gl * sig
            right += gr * sig

    elif mode == "dna_duplex":
        # #17 Watson-Crick-Franklin Antiparallel Double Helix (2.40 rad groove offset + 10.5 bp/turn)
        bp_pulse = 0.78 + 0.22 * np.cos(two_pi * 10.5 * u)
        for v in voices:
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            strand = float(v["modParam"])

            direction = -1.0 if strand in (2.0, 4.0) else 1.0
            pan_t = pan0 * np.cos(two_pi * 1.5 * u + ph0)
            phase = two_pi * f0 * t + direction * 0.45 * np.sin(two_pi * 1.5 * u + ph0)
            sig = amp * bp_pulse * np.sin(phase)
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

    elif mode == "ctc_inversion":
        # #24 Gödel Rotating Universe CTC: light-cone tipping & time-reversal symmetry fold around u = 0.5
        fold = np.cos(math.pi * (u - 0.5))  # Peaks at critical radius r_c
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])

            # Symmetric time parameter tau(u) = 4 * u * (1 - u) returns to origin along closed timelike loop!
            tau_loop = 4.0 * u * (1.0 - u)
            inst_phase = two_pi * f0 * (t + 0.18 * dur * tau_loop) + ph0
            sig = amp * (0.45 + 0.55 * fold) * np.sin(inst_phase)
            pan_t = np.sin(two_pi * u + idx * 0.8)
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

    elif mode == "discrete_steps":
        # #09 Theodorus, #10 Ulam, #27 Sacks: discrete root / prime crystalline plucks + harmonic bed
        n_v = max(len(voices), 1)
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            pan0 = float(v["pan"])

            # Trigger 2 spiral revolution plucks per voice
            env = np.full_like(t, 0.24)
            for rev in (0.0, 0.5):
                t0 = (rev + 0.45 * (idx / float(n_v))) * dur
                dt = t - t0
                m = dt >= 0.0
                env[m] += 0.78 * (1.0 - np.exp(-dt[m] / 0.006)) * np.exp(-dt[m] / 0.42)
            sig = amp * env * (np.sin(two_pi * f0 * t) + 0.20 * np.sin(two_pi * 2.0 * f0 * t))
            gl, gr = equal_power_pan(pan0 * np.cos(two_pi * u + idx))
            left += gl * sig
            right += gr * sig

    elif mode in ("fresnel_fm", "torus_fm"):
        # #07 Clothoid, #16 Torus Knot, #18 Superhelix, #22 Brownian, #26 Curlicue
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])
            ratio = float(v["modParam"])

            if mode == "fresnel_fm":
                # Quadratic curvature growth κ(s) ∝ s -> quadratic FM index
                fm_idx = 1.6 * (u ** 1.8)
                mod_freq = f0 * (1.0 + 0.25 * timbre)
            else:
                # (p, q) toroidal winding modulation
                fm_idx = 0.85 + 0.45 * np.sin(two_pi * u)
                mod_freq = f0 * (sweep if sweep > 0.2 else 1.5)

            mod = fm_idx * np.sin(two_pi * (0.5 * mod_freq) * t + ph0)
            sig = amp * np.sin(two_pi * f0 * t + mod + 0.2 * ratio)
            pan_t = pan0 * np.cos(two_pi * (1.2 + 0.2 * idx) * u + ph0)
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

    elif mode == "damped_mobius":
        # #11 Möbius Loxodromic & Smith Chart: inward damped spiral + conformal reflection echo
        decay = 0.32 + 0.68 * np.exp(-2.1 * u)
        refl = 0.45 * np.exp(-3.5 * ((u - 0.62) ** 2) / 0.08)
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])

            glide = 1.0 - 0.14 * u
            sig = amp * (decay + refl) * np.sin(two_pi * f0 * glide * t + ph0)
            pan_t = pan0 * decay * np.cos(two_pi * 2.0 * u + idx)
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

    else:
        # Classical & 3D/Higher-Dim Erlangen engines:
        # `polar_sweep`, `log_selfsim`, `rotary_3d`, `quasi_chord`
        glide_exp = 0.22 if sweep >= 1.0 else -0.22
        ratio_end = max(min(sweep, 3.0), 0.35)
        for idx, v in enumerate(voices):
            f0 = float(v["freqHz"])
            amp = float(v["amp"])
            ph0 = float(v["phaseRad"])
            pan0 = float(v["pan"])

            if mode in ("polar_sweep", "log_selfsim"):
                # Smooth analytical pitch sweep reflecting polar radius evolution r(θ)
                k_rate = (ratio_end ** abs(glide_exp)) - 1.0
                if glide_exp < 0:
                    k_rate = (1.0 / (1.0 + abs(k_rate))) - 1.0
                inst_phase = two_pi * f0 * (t + 0.5 * k_rate * (t ** 2) / dur) + ph0
            else:
                # 3D Helix / Lie / Hilbert rotary quadrature Doppler modulation
                doppler = 0.28 * np.sin(two_pi * (1.5 + 0.25 * idx) * u + ph0)
                inst_phase = two_pi * f0 * t + doppler + ph0

            sig = amp * (np.sin(inst_phase) + 0.15 * np.sin(2.0 * inst_phase))
            rot_speed = 2.0 if mode == "rotary_3d" else 1.0
            pan_t = np.clip(pan0 * np.cos(two_pi * rot_speed * u + 0.6 * idx), -1.0, 1.0)
            gl, gr = equal_power_pan(pan_t)
            left += gl * sig
            right += gr * sig

    # Add subtle gallery stereo hall reflection
    left, right = add_stereo_hall(left, right, sr)

    # Click-free raised-cosine fade-in (80 ms) & fade-out (220 ms)
    fade_in_n = int(0.08 * sr)
    fade_out_n = int(0.22 * sr)
    env_master = np.ones(n_samples, dtype=np.float64)
    if fade_in_n > 0:
        env_master[:fade_in_n] = 0.5 * (1.0 - np.cos(math.pi * np.arange(fade_in_n) / fade_in_n))
    if fade_out_n > 0:
        env_master[-fade_out_n:] = 0.5 * (1.0 + np.cos(math.pi * np.arange(fade_out_n) / fade_out_n))

    left *= env_master
    right *= env_master

    # Peak normalize & soft-limit to -1.2 dBFS (0.87) for warm, distortion-free playback
    stereo = np.stack([left, right], axis=1)
    peak = float(np.max(np.abs(stereo)))
    if peak > 1e-9:
        stereo = stereo / peak
    stereo = np.tanh(1.18 * stereo) / math.tanh(1.18) * 0.87
    return stereo


def write_wav_16bit(path: Path, stereo: np.ndarray, sr: int = 44100) -> None:
    pcm = np.clip(np.round(stereo * 32767.0), -32767, 32767).astype("<i2")
    with wave.open(str(path), "wb") as wf:
        wf.setnchannels(2)
        wf.setsampwidth(2)
        wf.setframerate(sr)
        wf.writeframes(pcm.tobytes())


def encode_mp3(ffmpeg_bin: str, wav_path: Path, mp3_path: Path) -> None:
    mp3_path.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        ffmpeg_bin,
        "-y",
        "-hide_banner",
        "-loglevel",
        "error",
        "-i",
        str(wav_path),
        "-vn",
        "-ar",
        "44100",
        "-ac",
        "2",
        "-codec:a",
        "libmp3lame",
        "-b:a",
        "128k",
        str(mp3_path),
    ]
    subprocess.run(cmd, check=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Synthesize 6s stereo mathematical audio (.mp3) from Agda's AudioSynth profiles."
    )
    parser.add_argument(
        "--ids",
        type=str,
        default=None,
        help="Comma-separated exhibit IDs or ranges, e.g. `--ids 39,40` or `--ids 01-05`.",
    )
    parser.add_argument(
        "--all",
        action="store_true",
        help="Synthesize and package all 40 exhibits (#01 – #40) into docs/media/spiral-XX.mp3.",
    )
    parser.add_argument(
        "--keep-wav",
        action="store_true",
        help="Also retain intermediate 16-bit stereo .wav files next to the .mp3 outputs.",
    )
    args = parser.parse_args()

    catalog = load_profiles()
    sr = int(catalog.get("sampleRateHz", 44100))
    by_id: Dict[str, Dict] = {item["id"]: item for item in catalog["exhibits"]}
    available_ids = sorted(by_id.keys())

    target_ids = parse_id_selection(args.ids, args.all, available_ids)
    ffmpeg_bin = resolve_ffmpeg()
    MEDIA_DIR.mkdir(parents=True, exist_ok=True)

    print(
        f"[AudioSynth] Generator: {catalog.get('generator')} | "
        f"Targets: {len(target_ids)} exhibit(s) ({', '.join(target_ids)})"
    )

    with tempfile.TemporaryDirectory(prefix="spirals_audio_") as tmp_dir:
        tmp_root = Path(tmp_dir)
        for ex_id in target_ids:
            prof = by_id[ex_id]
            stereo = synthesize_exhibit(prof, sr=sr)
            mp3_out = MEDIA_DIR / f"spiral-{ex_id}.mp3"
            wav_path = (MEDIA_DIR / f"spiral-{ex_id}.wav") if args.keep_wav else (tmp_root / f"spiral-{ex_id}.wav")

            write_wav_16bit(wav_path, stereo, sr=sr)
            encode_mp3(ffmpeg_bin, wav_path, mp3_out)

            rms_l = float(np.sqrt(np.mean(stereo[:, 0] ** 2)))
            rms_r = float(np.sqrt(np.mean(stereo[:, 1] ** 2)))
            size_kb = mp3_out.stat().st_size / 1024.0
            print(
                f"  [OK] #{ex_id} {prof['title']} [{prof['engineMode']}] -> "
                f"{mp3_out.relative_to(REPO_ROOT)} ({size_kb:.1f} KB, RMS L={rms_l:.3f} R={rms_r:.3f})"
            )

    print(f"[AudioSynth] Successfully packaged {len(target_ids)} MP3 track(s) in {MEDIA_DIR.relative_to(REPO_ROOT)}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
