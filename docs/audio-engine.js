/**
 * Spirals of Erlangen — Interactive Mathematical Audio Engine (`docs/audio-engine.js`)
 * ====================================================================================
 * Coordinates native HTML5 `<audio controls>` playback across all 40 exhibit cards and
 * provides an in-browser WebAudio 44.1 kHz stereo mathematical synthesizer driven directly
 * by Agda 2.8's formal acoustic catalog (`audio-profiles.json`).
 */
(function () {
  "use strict";

  let catalogById = {};
  let audioCtx = null;
  let activeWebSource = null;
  let activeBtn = null;

  function equalPowerPan(pan) {
    const clamped = Math.max(-1, Math.min(1, pan));
    const angle = (clamped + 1) * (Math.PI / 4);
    return [Math.cos(angle), Math.sin(angle)];
  }

  async function loadProfiles() {
    if (Object.keys(catalogById).length > 0) return catalogById;
    try {
      const resp = await fetch("audio-profiles.json");
      if (resp.ok) {
        const data = await resp.json();
        (data.exhibits || []).forEach((item) => {
          catalogById[item.id] = item;
        });
      }
    } catch (err) {
      console.warn("[AudioEngine] Could not fetch audio-profiles.json:", err);
    }
    return catalogById;
  }

  function stopWebSynth() {
    if (activeWebSource) {
      try {
        activeWebSource.stop();
      } catch (_) {}
      activeWebSource.disconnect();
      activeWebSource = null;
    }
    if (activeBtn) {
      activeBtn.classList.remove("is-playing");
      activeBtn.textContent = "⚡ Live Synth";
      activeBtn = null;
    }
  }

  function pauseAllNativeAudio(exceptEl) {
    document.querySelectorAll("audio.spiral-audio").forEach((el) => {
      if (el !== exceptEl && !el.paused) {
        el.pause();
      }
    });
  }

  /**
   * Synthesize a 6.0-second stereo AudioBuffer directly from Agda's `AudioProfile`.
   */
  function synthesizeBuffer(ctx, prof) {
    const sr = ctx.sampleRate || 44100;
    const dur = prof.durationSec || 6.0;
    const n = Math.floor(dur * sr);
    const buffer = ctx.createBuffer(2, n, sr);
    const left = buffer.getChannelData(0);
    const right = buffer.getChannelData(1);

    const twoPi = 2 * Math.PI;
    const mode = prof.engineMode;
    const baseF = prof.baseFreqHz || 220;
    const sweep = prof.sweepRatio || 1.5;
    const timbre = prof.timbreParam || 1.0;
    const voices = prof.voices || [];

    const epigraph =
      "Music is a hidden arithmetic exercise of the soul, which does not know that it is counting.";
    const lydianNotes = [261.63, 293.66, 329.63, 369.99, 392.0, 440.0, 493.88, 523.25, 587.33, 659.25];

    for (let i = 0; i < n; i++) {
      const t = i / sr;
      const u = t / dur;
      let sL = 0;
      let sR = 0;

      if (mode === "leibniz_fourier") {
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          const onset = 0.032 * k;
          const gate = 0.5 * (1 + Math.tanh((u - onset) / 0.04));
          const shimmer = 0.78 + 0.22 * Math.cos(twoPi * 0.25 * v.modParam * u + v.phaseRad);
          const ph = twoPi * v.freqHz * t + v.phaseRad;
          const sig = v.amp * gate * shimmer * (Math.sin(ph) + 0.14 * Math.sin(2 * ph));
          const [gL, gR] = equalPowerPan(v.pan * Math.cos(twoPi * 0.5 * u + 0.3 * k));
          sL += gL * sig;
          sR += gR * sig;
        }
        const pedal = 0.3 * Math.sin(twoPi * 65.4064 * t) + 0.18 * Math.sin(twoPi * 98.1096 * t);
        sL += pedal;
        sR += pedal;
        if (t >= 0.18 && t < dur - 0.35) {
          const span = dur - 0.58;
          const pos = ((t - 0.18) / span) * epigraph.length;
          const j = Math.floor(pos);
          if (j >= 0 && j < epigraph.length) {
            const code = epigraph.charCodeAt(j);
            if (code > 46) {
              const dt = t - (0.18 + (j / epigraph.length) * span);
              const env = (1 - Math.exp(-dt / 0.004)) * Math.exp(-dt / 0.065);
              const noteF = lydianNotes[(code - 65) % lydianNotes.length];
              const pluck = 0.15 * env * Math.sin(twoPi * noteF * t);
              const thetaJ = 0.5 * Math.PI - (twoPi * j) / epigraph.length;
              const [gL, gR] = equalPowerPan(0.75 * Math.cos(thetaJ));
              sL += gL * pluck;
              sR += gR * pluck;
            }
          }
        }
      } else if (mode === "langlands_phaselock") {
        const uLock = Math.min(1, u / 0.68);
        const remInt = (0.68 * dur * (1 - Math.pow(1 - uLock, 4))) / 4;
        const lockGlow = 0.22 * uLock * uLock;
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          const phAlign = v.phaseRad * Math.pow(1 - uLock, 2);
          const ph = twoPi * (v.freqHz * t + v.modParam * remInt) + phAlign;
          const sig = v.amp * (Math.sin(ph) + lockGlow * Math.sin(2 * ph));
          const panT = v.pan * (1 - 0.62 * uLock * uLock);
          const [gL, gR] = equalPowerPan(panT);
          sL += gL * sig;
          sR += gR * sig;
        }
        const pedal = 0.28 * Math.pow(uLock, 1.5) * Math.sin(twoPi * 110 * t);
        sL += pedal;
        sR += pedal;
      } else if (mode === "bsd_storm_eye") {
        const dist = Math.abs(u - 0.5) * 2;
        const eyeBell = Math.exp(-Math.pow((u - 0.5) / 0.18, 2));
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          if (k < 2) {
            const env = 0.65 + 0.55 * eyeBell;
            const sig =
              v.amp *
              env *
              (Math.sin(twoPi * v.freqHz * t) + 0.25 * eyeBell * Math.sin(twoPi * 1.5 * v.freqHz * t));
            sL += 0.72 * sig;
            sR += 0.72 * sig;
          } else {
            const swirlHz = 0.18 * v.modParam * (u - 0.5);
            const ph = twoPi * (v.freqHz * t + 0.5 * swirlHz * t) + v.phaseRad * dist;
            const env = 0.35 + 0.65 * Math.pow(dist, 0.85);
            const panT = v.pan * Math.cos(twoPi * (0.5 + 0.08 * Math.abs(v.modParam)) * u);
            const sig = v.amp * env * Math.sin(ph);
            const [gL, gR] = equalPowerPan(panT);
            sL += gL * sig;
            sR += gR * sig;
          }
        }
      } else if (mode === "shepard_loop") {
        const nOct = voices.length || 6;
        const fMin = 55;
        for (let k = 0; k < nOct; k++) {
          const xT = k + u;
          const ph =
            twoPi * fMin * Math.pow(2, k) * (dur / Math.LN2) * (Math.pow(2, u) - 1);
          const bell = Math.exp(-0.5 * Math.pow((xT - 2.5) / 1.25, 2));
          const sig = 0.55 * bell * Math.sin(ph);
          const [gL, gR] = equalPowerPan(0.65 * Math.sin(twoPi * (u + k / nOct)));
          sL += gL * sig;
          sR += gR * sig;
        }
      } else if (mode === "taylor_orthogonal") {
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          const onset = 0.07 * k;
          const gate = 0.5 * (1 + Math.tanh((u - onset) / 0.035));
          const pluck = 0.45 * Math.exp(-Math.max(0, u - onset) / 0.08) * gate;
          const ph = twoPi * v.freqHz * t + v.phaseRad;
          const sig = v.amp * (gate + pluck) * (Math.sin(ph) + 0.18 * Math.cos(2 * ph));
          const [gL, gR] = equalPowerPan(v.pan);
          sL += gL * sig;
          sR += gR * sig;
        }
      } else if (mode === "dirichlet_log_chord") {
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          const env = 0.68 + 0.32 * Math.sin(twoPi * 0.25 * (k + 1) * u + v.phaseRad);
          const ph =
            twoPi * v.freqHz * t +
            v.modParam * Math.sin(twoPi * 0.175 * (k + 1) * u) +
            v.phaseRad;
          const sig = v.amp * env * (Math.sin(ph) + 0.16 * Math.sin(2 * ph));
          const [gL, gR] = equalPowerPan(v.pan + 0.22 * Math.sin(twoPi * u * (0.4 + 0.1 * k)));
          sL += gL * sig;
          sR += gR * sig;
        }
      } else if (mode === "mod2_arpeggio") {
        const stepDur = dur / Math.max(voices.length, 1);
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          const dt = t - k * stepDur;
          if (dt >= 0) {
            const active = v.modParam > 0.5;
            const tau = active ? 0.38 : 0.12;
            const env = (1 - Math.exp(-dt / 0.008)) * Math.exp(-dt / tau);
            const sig =
              v.amp *
              env *
              (Math.sin(twoPi * v.freqHz * t) +
                (active ? 0.28 : 0.05) * Math.sin(twoPi * 1.58496 * v.freqHz * t));
            const [gL, gR] = equalPowerPan(v.pan);
            sL += gL * sig;
            sR += gR * sig;
          }
        }
        const pad = 0.2 * Math.sin(twoPi * 165 * t) + 0.12 * Math.sin(twoPi * 247.5 * t);
        sL += pad;
        sR += pad;
      } else if (mode === "cf_alternating") {
        const seg = dur / Math.max(voices.length, 1);
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          const cT = (k + 0.5) * seg;
          const w = seg * (k === voices.length - 1 ? 1.35 : 0.85);
          let win = Math.exp(-0.5 * Math.pow((t - cT) / w, 2));
          if (k === voices.length - 1) {
            win = Math.max(win, 0.5 * (1 + Math.tanh((t - cT) / 0.25)));
          }
          const sig =
            v.amp * win * (0.72 * Math.sin(twoPi * v.freqHz * t) + 0.38 * Math.sin(twoPi * baseF * t));
          const [gL, gR] = equalPowerPan(v.pan);
          sL += gL * sig;
          sR += gR * sig;
        }
      } else if (mode === "fibonacci_pulse") {
        const pT = 0.6 * Math.pow(8.0 / 0.6, u);
        const shapeExp = Math.max(0.25, Math.min(3.2, 2.0 / pT));
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          const pulsePhase = (v.modParam * u) % 1;
          const pulseEnv = 0.35 + 0.65 * Math.exp(-pulsePhase / 0.22);
          const raw = Math.sin(twoPi * v.freqHz * t + v.phaseRad);
          const shaped = (raw >= 0 ? 1 : -1) * Math.pow(Math.abs(raw), shapeExp);
          const [gL, gR] = equalPowerPan(v.pan * Math.cos(twoPi * u));
          sL += gL * v.amp * pulseEnv * shaped;
          sR += gR * v.amp * pulseEnv * shaped;
        }
      } else if (mode === "padic_octaves" || mode === "suslin_aperiodic") {
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          const modEnv = 0.6 + 0.4 * Math.cos(twoPi * (0.35 + 0.3 * v.modParam) * u + v.phaseRad);
          const drift = 0.38 * Math.sin(twoPi * 0.31 * (k + 1) * u);
          const sig = v.amp * modEnv * Math.sin(twoPi * v.freqHz * t + drift + v.phaseRad);
          const [gL, gR] = equalPowerPan(v.pan * Math.cos(twoPi * 0.28 * (k + 1) * u));
          sL += gL * sig;
          sR += gR * sig;
        }
      } else {
        const ratioEnd = Math.max(0.35, Math.min(3.0, sweep));
        const kRate =
          sweep >= 1 ? Math.pow(ratioEnd, 0.22) - 1 : 1 / Math.pow(1 / ratioEnd, 0.22) - 1;
        for (let k = 0; k < voices.length; k++) {
          const v = voices[k];
          let ph;
          if (mode === "fresnel_fm" || mode === "torus_fm") {
            const fmIdx = mode === "fresnel_fm" ? 1.5 * Math.pow(u, 1.8) : 0.9;
            const mod = fmIdx * Math.sin(twoPi * 0.5 * v.freqHz * (1 + 0.2 * timbre) * t + v.phaseRad);
            ph = twoPi * v.freqHz * t + mod;
          } else {
            ph = twoPi * v.freqHz * (t + (0.5 * kRate * t * t) / dur) + v.phaseRad;
          }
          const sig = v.amp * (Math.sin(ph) + 0.15 * Math.sin(2 * ph));
          const [gL, gR] = equalPowerPan(v.pan * Math.cos(twoPi * 1.4 * u + 0.6 * k));
          sL += gL * sig;
          sR += gR * sig;
        }
      }

      left[i] = sL;
      right[i] = sR;
    }

    // Smooth raised-cosine fade-in / fade-out + peak normalization
    const fadeIn = Math.floor(0.08 * sr);
    const fadeOut = Math.floor(0.22 * sr);
    let peak = 1e-6;
    for (let i = 0; i < n; i++) {
      let env = 1.0;
      if (i < fadeIn) env = 0.5 * (1 - Math.cos((Math.PI * i) / fadeIn));
      else if (i >= n - fadeOut) env = 0.5 * (1 + Math.cos((Math.PI * (i - (n - fadeOut))) / fadeOut));
      left[i] *= env;
      right[i] *= env;
      const aL = Math.abs(left[i]);
      const aR = Math.abs(right[i]);
      if (aL > peak) peak = aL;
      if (aR > peak) peak = aR;
    }
    const scale = 0.85 / peak;
    for (let i = 0; i < n; i++) {
      left[i] *= scale;
      right[i] *= scale;
    }
    return buffer;
  }

  async function toggleLiveSynth(exhibitId, btnEl) {
    if (activeBtn === btnEl) {
      stopWebSynth();
      return;
    }
    stopWebSynth();
    pauseAllNativeAudio(null);

    await loadProfiles();
    const prof = catalogById[exhibitId];
    if (!prof) {
      alert("Acoustic profile #" + exhibitId + " could not be loaded.");
      return;
    }
    if (!audioCtx) {
      const AC = window.AudioContext || window.webkitAudioContext;
      audioCtx = new AC();
    }
    if (audioCtx.state === "suspended") {
      await audioCtx.resume();
    }

    btnEl.disabled = true;
    btnEl.textContent = "⏳ Synthesizing…";
    setTimeout(() => {
      const buf = synthesizeBuffer(audioCtx, prof);
      const src = audioCtx.createBufferSource();
      src.buffer = buf;
      src.connect(audioCtx.destination);
      activeWebSource = src;
      activeBtn = btnEl;
      btnEl.disabled = false;
      btnEl.classList.add("is-playing");
      btnEl.textContent = "⏹ Stop Synth";
      src.onended = () => {
        if (activeWebSource === src) {
          stopWebSynth();
        }
      };
      src.start();
    }, 15);
  }

  function syncPlayButton(audioEl, playing) {
    const id = audioEl.getAttribute("data-exhibit-id");
    if (!id) return;
    const btn = document.querySelector('button.play-toggle-btn[data-exhibit-id="' + id + '"]');
    if (!btn) return;
    if (playing) {
      btn.classList.add("is-playing");
      btn.textContent = "⏸ Pause";
    } else {
      btn.classList.remove("is-playing");
      btn.textContent = "▶ Play";
    }
  }

  function initGalleryAudio() {
    document.querySelectorAll("audio.spiral-audio").forEach((audioEl) => {
      audioEl.addEventListener("contextmenu", (e) => e.preventDefault());
      audioEl.addEventListener("play", () => {
        stopWebSynth();
        pauseAllNativeAudio(audioEl);
        syncPlayButton(audioEl, true);
      });
      audioEl.addEventListener("pause", () => {
        syncPlayButton(audioEl, false);
      });
      audioEl.addEventListener("ended", () => {
        syncPlayButton(audioEl, false);
      });
    });

    document.querySelectorAll("button.play-toggle-btn").forEach((btn) => {
      btn.addEventListener("click", () => {
        const id = btn.getAttribute("data-exhibit-id");
        const audioEl = document.getElementById("audio-" + id);
        if (!audioEl) return;
        if (audioEl.paused) {
          stopWebSynth();
          pauseAllNativeAudio(audioEl);
          audioEl.play().catch(() => {
            const synthBtn = document.querySelector(
              'button.live-synth-btn[data-exhibit-id="' + id + '"]'
            );
            if (synthBtn) toggleLiveSynth(id, synthBtn);
          });
        } else {
          audioEl.pause();
        }
      });
    });

    document.querySelectorAll("button.live-synth-btn").forEach((btn) => {
      btn.addEventListener("click", () => {
        const id = btn.getAttribute("data-exhibit-id");
        toggleLiveSynth(id, btn);
      });
    });
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", initGalleryAudio);
  } else {
    initGalleryAudio();
  }
})();
